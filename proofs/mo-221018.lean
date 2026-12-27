import OMAStatements.S_mo_221018

open UpperHalfPlane ModularForm Complex Filter Topology Polynomial Function.Periodic
open scoped MatrixGroups Manifold

namespace MO221018Proof

open OMA.S_mo_221018 Function.Periodic ModularGroup CongruenceSubgroup


/-! ### Section 1: Basic properties of `jInv`, value `3457/2` via 1D IVT -/

lemma jInv_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jInv := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE4 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp
    (ModularFormClass.holo CuspForm.discriminant)
  have hj : (jInv ∘ UpperHalfPlane.ofComplex) =
      fun z => ((ModularForm.E₄ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) z ^ 3 /
        ((CuspForm.discriminant : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) z := rfl
  rw [hj]
  refine (hE4.pow 3).div hΔ fun z _ => ?_
  exact ModularForm.discriminant_ne_zero (ofComplex z)

lemma jInv_sl2z_invariant (γ : SL(2, ℤ)) (z : ℍ) : jInv (γ • z) = jInv z := by
  have hE4 : ModularForm.E₄ (γ • z) =
      (denom (γ : GL (Fin 2) ℝ) z) ^ (4 : ℤ) * ModularForm.E₄ z := by
    have : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) (CongruenceSubgroup.Gamma 1) 4 :=
      CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
    simpa [sl_moeb] using SlashInvariantForm.slash_action_eqn_SL'' ModularForm.E₄
      (CongruenceSubgroup.mem_Gamma_one γ) z
  have hΔ : ModularForm.discriminant (γ • z) =
      (denom (γ : GL (Fin 2) ℝ) z) ^ (12 : ℤ) * ModularForm.discriminant z := by
    have : SlashInvariantFormClass (CuspForm 𝒮ℒ 12) (CongruenceSubgroup.Gamma 1) 12 :=
      CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
    simpa [sl_moeb] using SlashInvariantForm.slash_action_eqn_SL'' CuspForm.discriminant
      (CongruenceSubgroup.mem_Gamma_one γ) z
  have hd : denom (γ : GL (Fin 2) ℝ) z ≠ 0 := denom_ne_zero _ z
  simp only [jInv, hE4, hΔ]
  have hpow : ((denom (γ : GL (Fin 2) ℝ) z) ^ (4 : ℤ)) ^ 3 =
      (denom (γ : GL (Fin 2) ℝ) z) ^ (12 : ℤ) := by
    norm_cast; ring
  rw [mul_pow, hpow, mul_div_mul_left _ _ (zpow_ne_zero 12 hd)]

lemma E6_I_eq_zero : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) (CongruenceSubgroup.Gamma 1) 6 :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  have hS := SlashInvariantForm.slash_action_eqn_SL'' ModularForm.E₆
    (CongruenceSubgroup.mem_Gamma_one ModularGroup.S) UpperHalfPlane.I
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp [UpperHalfPlane.coe_I]
  have hden : denom (ModularGroup.S : GL (Fin 2) ℝ) UpperHalfPlane.I = Complex.I := by
    change (((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) : ℂ) * Complex.I +
      (((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) : ℂ) = Complex.I
    simp [ModularGroup.S]
  rw [hSI, hden] at hS
  have hI6 : (Complex.I : ℂ) ^ (6 : ℤ) = -1 := by
    change Complex.I ^ (6 : ℕ) = -1
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [hI6] at hS
  have h2 : (2 : ℂ) * ModularForm.E₆ UpperHalfPlane.I = 0 := by linear_combination hS
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma jInv_I : jInv UpperHalfPlane.I = 1728 := by
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq UpperHalfPlane.I
  rw [E6_I_eq_zero] at hΔ
  have hΔ' : ModularForm.discriminant UpperHalfPlane.I =
      ModularForm.E₄ UpperHalfPlane.I ^ 3 / 1728 := by simpa using hΔ
  have hΔne : ModularForm.discriminant UpperHalfPlane.I ≠ 0 :=
    ModularForm.discriminant_ne_zero UpperHalfPlane.I
  have hE4ne : ModularForm.E₄ UpperHalfPlane.I ^ 3 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hΔ'; exact hΔne hΔ'
  have hE4ne1 : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := fun h0 =>
    hE4ne (by rw [h0, zero_pow (by norm_num)])
  simp only [jInv, hΔ']
  field_simp [hE4ne1]

noncomputable def imPt (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨(t : ℂ) * Complex.I, by simp [ht]⟩

lemma qParam_one_imPt (t : ℝ) (ht : 0 < t) :
    qParam 1 (imPt t ht) = ((Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
  simp only [qParam, imPt, UpperHalfPlane.coe_mk]
  rw [Complex.ofReal_exp]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (t : ℂ)) * hI

lemma E4_coeff_factor : -(2 * (4 : ℕ) / _root_.bernoulli 4 : ℂ) = 240 := by
  have h1 := ModularForm.E₄_qExpansion_coeff_one
  have h2 := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  change (qExpansion 1 ModularForm.E₄).coeff 1 = _ at h2
  rw [h1] at h2
  simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h2
  exact h2.symm

lemma E4_imPt_real_and_ge_one (t : ℝ) (ht : 0 < t) :
    (ModularForm.E₄ (imPt t ht)).im = 0 ∧ 1 ≤ (ModularForm.E₄ (imPt t ht)).re := by
  have hq := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ (imPt t ht)
  change ModularForm.E₄ (imPt t ht) = _ at hq
  have hfac : -(2 * (4 : ℕ) / _root_.bernoulli 4 : ℂ) = 240 := E4_coeff_factor
  have hcexp : Complex.exp (2 * Real.pi * Complex.I * (imPt t ht : ℂ)) =
      ((Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
    simpa [qParam] using qParam_one_imPt t ht
  have hterm : ∀ n : ℕ+,
      ((ArithmeticFunction.sigma (4 - 1) n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (imPt t ht : ℂ)) ^ (n : ℤ)) =
      (((ArithmeticFunction.sigma 3 n : ℝ) *
        Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) := by
    intro n
    rw [hcexp, zpow_natCast]
    push_cast; rfl
  have htsum_eq : ∑' n : ℕ+, (ArithmeticFunction.sigma (4 - 1) n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (imPt t ht : ℂ)) ^ (n : ℤ) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℝ) *
        Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) := by
    rw [tsum_congr hterm, Complex.ofReal_tsum]
  have hE4_eq : ModularForm.E₄ (imPt t ht) =
      ((1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℝ) *
        Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) := by
    have hfac' : (2 * (4 : ℕ) / _root_.bernoulli 4 : ℂ) = -240 := by linear_combination -hfac
    rw [hq, htsum_eq, hfac']
    push_cast; ring
  rw [hE4_eq]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  have hnonneg : 0 ≤ ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℝ) *
      Real.exp (-2 * Real.pi * t) ^ (n : ℕ) :=
    tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)
  linarith

lemma discriminant_imPt_real_and_pos (t : ℝ) (ht : 0 < t) :
    (ModularForm.discriminant (imPt t ht)).im = 0 ∧
      0 < (ModularForm.discriminant (imPt t ht)).re := by
  have hΔ := ModularForm.discriminant_eq_q_prod (imPt t ht)
  change ModularForm.discriminant (imPt t ht) = _ at hΔ
  rw [qParam_one_imPt t ht] at hΔ
  set r : ℝ := Real.exp (-2 * Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hterm : ∀ n : ℕ, (1 - eta_q n (imPt t ht)) ^ 24 =
      (((1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    have hcexp : Complex.exp (2 * Real.pi * Complex.I * (imPt t ht : ℂ)) = (r : ℂ) := by
      simpa [qParam, r] using qParam_one_imPt t ht
    rw [hcexp]; push_cast; rfl
  have hm_c : Multipliable (fun n : ℕ => (((1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ)) := by
    have hm1 := ModularForm.multipliable_one_sub_pow (q := (r : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
    refine (hm1.pow 24).congr fun n => ?_
    push_cast; rfl
  have hm_r : Multipliable (fun n : ℕ => (1 - r ^ (n + 1)) ^ 24) := by
    have hre : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1 - r ^ (n + 1)) ^ 24) atTop
        (𝓝 (∏' n : ℕ, (((1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ)).re) := by
      have := (Complex.continuous_re.tendsto _).comp hm_c.hasProd
      refine this.congr fun s => ?_
      have hcast : (∏ n ∈ s, (((1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ)) =
          ((∏ n ∈ s, (1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ) := by push_cast; rfl
      rw [Function.comp_apply, hcast, Complex.ofReal_re]
    exact ⟨_, hre⟩
  have hprod_eq : ∏' n : ℕ, (1 - eta_q n (imPt t ht)) ^ 24 =
      ((∏' n : ℕ, (1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ) := by
    rw [tprod_congr hterm]
    have h1 : HasProd (fun n : ℕ => (((1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ))
        ((∏' n : ℕ, (1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ) := by
      have := (Complex.continuous_ofReal.tendsto _).comp hm_r.hasProd
      refine this.congr fun s => ?_
      change ((∏ n ∈ s, (1 - r ^ (n + 1)) ^ 24 : ℝ) : ℂ) = _
      push_cast; rfl
    exact h1.tprod_eq
  rw [hΔ, hprod_eq, ← Complex.ofReal_mul]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  have hne : ModularForm.discriminant (imPt t ht) ≠ 0 := ModularForm.discriminant_ne_zero _
  rw [hΔ, hprod_eq, ← Complex.ofReal_mul] at hne
  have hne_r : r * ∏' n : ℕ, (1 - r ^ (n + 1)) ^ 24 ≠ 0 := by
    intro h0; exact hne (by rw [h0, Complex.ofReal_zero])
  have hnonneg : 0 ≤ ∏' n : ℕ, (1 - r ^ (n + 1)) ^ 24 :=
    ge_of_tendsto' hm_r.hasProd fun s => Finset.prod_nonneg fun n _ => by positivity
  exact lt_of_le_of_ne (mul_nonneg hr_pos.le hnonneg) hne_r.symm

lemma jInv_imPt_real_and_div (t : ℝ) (ht : 0 < t) :
    (jInv (imPt t ht)).im = 0 ∧
      (jInv (imPt t ht)).re =
        (ModularForm.E₄ (imPt t ht)).re ^ 3 / (ModularForm.discriminant (imPt t ht)).re := by
  have hE := E4_imPt_real_and_ge_one t ht
  have hD := discriminant_imPt_real_and_pos t ht
  have hEeq : ModularForm.E₄ (imPt t ht) = ((ModularForm.E₄ (imPt t ht)).re : ℂ) :=
    Complex.ext rfl (by simp [hE.1])
  have hDeq : ModularForm.discriminant (imPt t ht) =
      ((ModularForm.discriminant (imPt t ht)).re : ℂ) :=
    Complex.ext rfl (by simp [hD.1])
  have hj : jInv (imPt t ht) =
      (((ModularForm.E₄ (imPt t ht)).re ^ 3 /
        (ModularForm.discriminant (imPt t ht)).re : ℝ) : ℂ) := by
    simp only [jInv]
    rw [hEeq, hDeq]
    push_cast; rfl
  rw [hj]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩

lemma exists_jInv_eq_3457_div_2 : ∃ w₀ : ℍ, jInv w₀ = (3457 / 2 : ℂ) := by
  let g : ℝ → ℝ := fun t => if ht : 0 < t then (jInv (imPt t ht)).re else 0
  have hg_cont : ContinuousOn g (Set.Ici 1) := by
    have hcont_j : Continuous jInv := jInv_mdiff.continuous
    have him_cont : ContinuousOn (fun t : ℝ => UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))
        (Set.Ici 1) := by
      intro t ht
      have hpos : (0 : ℝ) < ((t : ℂ) * Complex.I).im := by
        simp; linarith [Set.mem_Ici.mp ht]
      have h1 : ContinuousAt UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I) :=
        (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) hpos).continuousAt
      have h2 : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.I) t :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      exact (h1.comp (f := fun s : ℝ => (s : ℂ) * Complex.I) h2).continuousWithinAt
    have hcomp : ContinuousOn (fun t : ℝ => (jInv (UpperHalfPlane.ofComplex
        ((t : ℂ) * Complex.I))).re) (Set.Ici 1) :=
      Complex.continuous_re.comp_continuousOn (hcont_j.comp_continuousOn him_cont)
    refine hcomp.congr fun t ht => ?_
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht)
    simp only [g, hpos, ↓reduceDIte]
    have hof : UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I) = imPt t hpos :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (t : ℂ) * Complex.I) (by simp [hpos])
    rw [hof]
  have hg1 : g 1 = 1728 := by
    have h1 : (0 : ℝ) < 1 := zero_lt_one
    simp only [g, h1, ↓reduceDIte]
    have hI : imPt 1 h1 = UpperHalfPlane.I := by ext; simp [imPt, UpperHalfPlane.coe_I]
    rw [hI, jInv_I]; norm_num
  have hlarge : ∃ T : ℝ, 1 ≤ T ∧ (3457 / 2 : ℝ) ≤ g T := by
    have hΔ0 : Tendsto (fun t : ℝ => ‖ModularForm.discriminant
        (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))‖) atTop (𝓝 0) := by
      have h0 : Tendsto (ModularForm.discriminant : ℍ → ℂ) atImInfty (𝓝 0) :=
        ModularForm.discriminant_isZeroAtImInfty
      have hnorm : Tendsto (fun τ : ℍ => ‖ModularForm.discriminant τ‖) atImInfty (𝓝 0) := by
        have h1 := (continuous_norm.tendsto (0 : ℂ)).comp h0
        rw [norm_zero] at h1
        exact h1
      have hpath : Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))
          atTop atImInfty := by
        rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpos : (0 : ℝ) < ((t : ℂ) * Complex.I).im := by simp [ht]
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
      exact hnorm.comp hpath
    have hev := (hΔ0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2000 by norm_num))).and
      (eventually_ge_atTop (1 : ℝ))
    obtain ⟨T, hTΔ, hT1⟩ := hev.exists
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hof : UpperHalfPlane.ofComplex ((T : ℂ) * Complex.I) = imPt T hTpos :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (T : ℂ) * Complex.I) (by simp [hTpos])
    rw [hof] at hTΔ
    have hE := E4_imPt_real_and_ge_one T hTpos
    have hD := discriminant_imPt_real_and_pos T hTpos
    have hDnorm : (ModularForm.discriminant (imPt T hTpos)).re < 1 / 2000 := by
      have hDeq : ModularForm.discriminant (imPt T hTpos) =
          ((ModularForm.discriminant (imPt T hTpos)).re : ℂ) :=
        Complex.ext rfl (by simp [hD.1])
      rw [hDeq, Complex.norm_real, Real.norm_of_nonneg hD.2.le] at hTΔ
      exact hTΔ
    refine ⟨T, hT1, ?_⟩
    simp only [g, hTpos, ↓reduceDIte]
    rw [(jInv_imPt_real_and_div T hTpos).2]
    have hE3 : (1 : ℝ) ≤ (ModularForm.E₄ (imPt T hTpos)).re ^ 3 :=
      one_le_pow₀ hE.2
    rw [le_div_iff₀ hD.2]
    linarith
  obtain ⟨T, hT1, hTg⟩ := hlarge
  have hmem : (3457 / 2 : ℝ) ∈ Set.Icc (g 1) (g T) := ⟨by linarith, hTg⟩
  obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc hT1
    (hg_cont.mono (fun x hx => hx.1)) hmem
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀.1
  refine ⟨imPt t₀ ht₀_pos, ?_⟩
  simp only [g, ht₀_pos, ↓reduceDIte] at hgt₀
  apply Complex.ext
  · rw [hgt₀]; norm_num
  · rw [(jInv_imPt_real_and_div t₀ ht₀_pos).1]; norm_num

lemma not_isIntegral_3457_div_2 : ¬ IsIntegral ℤ (3457 / 2 : ℂ) := by
  intro h
  have hq : IsIntegral ℤ (3457 / 2 : ℚ) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := h
    refine ⟨p, hp_monic, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero]
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (algebraMap ℤ ℚ) (3457 / 2 : ℚ) p) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (3457 / 2 : ℂ) p := by
      rw [Polynomial.hom_eval₂]
      have h1 : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
        IsScalarTower.algebraMap_eq ℤ ℚ ℂ
      have h2 : (algebraMap ℚ ℂ) (3457 / 2 : ℚ) = (3457 / 2 : ℂ) := by norm_num
      rw [h1, h2]
    rw [hmap, hp_eval]
  rw [IsIntegrallyClosed.isIntegral_iff] at hq
  obtain ⟨k, hk⟩ := hq
  have hk' : (2 : ℤ) * k = 3457 := by
    have : ((2 * k : ℤ) : ℚ) = (3457 : ℚ) := by
      push_cast
      have : (k : ℚ) = 3457 / 2 := by simpa using hk
      linarith
    exact_mod_cast this
  omega

/-! ### Section 2: Power-series engine (`HasPowerSeriesIn`) & Level-1 polynomial-in-`j` theorem -/

def HasPowerSeriesIn (S : Subring ℂ) (H : ℂ → ℂ) : Prop :=
  ∃ (c : ℕ → ℂ) (r : ℝ), 0 < r ∧ (∀ n, c n ∈ S) ∧
    ∀ q : ℂ, ‖q‖ < r → HasSum (fun n : ℕ => c n * q ^ n) (H q)

lemma exists_bound_of_summable_pow {c : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hc : Summable (fun n : ℕ => c n * (s : ℂ) ^ n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖c n‖ * s ^ n ≤ C := by
  have htend : Tendsto (fun n : ℕ => ‖c n * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
    have h1 := (continuous_norm.tendsto (0 : ℂ)).comp hc.tendsto_atTop_zero
    rw [norm_zero] at h1
    exact h1
  have hev := htend.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let B : ℝ := Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun n => ‖c n‖ * s ^ n)
  refine ⟨max B 1, le_trans zero_le_one (le_max_right _ _), fun n => ?_⟩
  by_cases hn : n < N
  · exact le_trans (Finset.le_sup' (fun k => ‖c k‖ * s ^ k)
      (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
  · have hlt := hN n (le_of_not_gt hn)
    have hnorm : ‖c n * (s : ℂ) ^ n‖ = ‖c n‖ * s ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    rw [hnorm] at hlt
    exact le_trans hlt.le (le_max_right _ _)

lemma summable_norm_of_summable_pow {c : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hc : Summable (fun n : ℕ => c n * (s : ℂ) ^ n)) {q : ℂ} (hq : ‖q‖ < s) :
    Summable (fun n : ℕ => ‖c n * q ^ n‖) := by
  obtain ⟨C, _, hC⟩ := exists_bound_of_summable_pow hs hc
  have hgeom : Summable (fun n : ℕ => C * (‖q‖ / s) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hs.le)
      ((div_lt_one hs).mpr hq)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow, div_pow]
  have hs0 : s ^ n ≠ 0 := pow_ne_zero n hs.ne'
  calc ‖c n‖ * ‖q‖ ^ n = (‖c n‖ * s ^ n) * (‖q‖ ^ n / s ^ n) := by field_simp [hs0]
    _ ≤ C * (‖q‖ ^ n / s ^ n) := mul_le_mul_of_nonneg_right (hC n) (by positivity)

lemma powerSeries_coeff_eq_zero_of_bound {a : ℕ → ℂ} {F : ℂ → ℂ} {r K : ℝ} {M : ℕ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (ha : ∀ q : ℂ, ‖q‖ < r → HasSum (fun n : ℕ => a n * q ^ n) (F q))
    (hF : ∀ q : ℂ, ‖q‖ < r → ‖F q‖ ≤ K * ‖q‖ ^ (M + 1)) :
    ∀ n ≤ M, a n = 0 := by
  intro n hnM
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hshift : ∀ q : ℂ, q ≠ 0 → ‖q‖ < r →
        HasSum (fun m : ℕ => a (n + m) * q ^ m) ((q ^ n)⁻¹ * F q) := by
      intro q hq0 hqr
      have h1 := (hasSum_nat_add_iff' n).mpr (ha q hqr)
      have hfin : ∑ i ∈ Finset.range n, a i * q ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hlt := Finset.mem_range.mp hi
          rw [ih i hlt (le_trans hlt.le hnM), zero_mul]
      simp only [hfin, sub_zero] at h1
      have h4 := h1.mul_left (q ^ n)⁻¹
      refine h4.congr_fun fun m => ?_
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
      rw [add_comm m n, pow_add]
      field_simp [hqn]
    set s : ℝ := r / 2
    have hs : 0 < s := half_pos hr
    have hs_lt : s < r := half_lt_self hr
    have hsc : Summable (fun m : ℕ => a (n + m) * (s : ℂ) ^ m) :=
      (hshift (s : ℂ) (by exact_mod_cast hs.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs_lt)).summable
    obtain ⟨C, _, hC⟩ := exists_bound_of_summable_pow hs hsc
    have hbound : ∀ t : ℝ, 0 < t → t < min (s / 2) 1 → ‖a n‖ ≤ (2 * C / s + K) * t := by
      intro t ht hts
      have ht_s2 : t < s / 2 := lt_of_lt_of_le hts (min_le_left _ _)
      have ht_1 : t < 1 := lt_of_lt_of_le hts (min_le_right _ _)
      have ht_lt_s : t < s := lt_trans ht_s2 (half_lt_self hs)
      have ht_lt_r : t < r := lt_trans ht_lt_s hs_lt
      have hsum_t := (hasSum_nat_add_iff' 1).mpr (hshift (t : ℂ) (by exact_mod_cast ht.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht_lt_r))
      simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero, mul_one] at hsum_t
      have hsnorm : Summable (fun m : ℕ => ‖a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖) := by
        have := summable_norm_of_summable_pow hs hsc (q := (t : ℂ))
          (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht_lt_s)
        exact (summable_nat_add_iff 1).mpr this
      have heq : a n = ((t : ℂ) ^ n)⁻¹ * F (t : ℂ) -
          ∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1) := by
        have hts : ∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1) =
            ((t : ℂ) ^ n)⁻¹ * F (t : ℂ) - a n := hsum_t.tsum_eq
        rw [hts]; ring
      have hF_bd : ‖((t : ℂ) ^ n)⁻¹ * F (t : ℂ)‖ ≤ K * t := by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hFt := hF (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht_lt_r)
        rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at hFt
        have htn : t ^ n ≠ 0 := pow_ne_zero n ht.ne'
        have hpow_le : t ^ (M + 1) ≤ t ^ (n + 1) :=
          pow_le_pow_of_le_one ht.le ht_1.le (Nat.add_le_add_right hnM 1)
        calc (t ^ n)⁻¹ * ‖F (t : ℂ)‖ ≤ (t ^ n)⁻¹ * (K * t ^ (M + 1)) :=
              mul_le_mul_of_nonneg_left hFt (by positivity)
          _ ≤ (t ^ n)⁻¹ * (K * t ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hK) (by positivity)
          _ = K * t := by rw [pow_succ]; field_simp [htn]
      have hts_lt : t / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith)
      have hgeom : Summable (fun m : ℕ => (C * (t / s)) * (t / s) ^ m) :=
        (summable_geometric_of_lt_one (div_nonneg ht.le hs.le) (by linarith)).mul_left _
      have hterm_le : ∀ m : ℕ, ‖a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖ ≤
          (C * (t / s)) * (t / s) ^ m := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hs0 : s ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hs.ne'
        calc ‖a (n + (m + 1))‖ * t ^ (m + 1)
            = ‖a (n + (m + 1))‖ * (s * (t / s)) ^ (m + 1) := by rw [mul_div_cancel₀ _ hs.ne']
          _ = (‖a (n + (m + 1))‖ * s ^ (m + 1)) * (t / s) ^ (m + 1) := by rw [mul_pow, mul_assoc]
          _ ≤ C * (t / s) ^ (m + 1) := mul_le_mul_of_nonneg_right (hC (m + 1)) (by positivity)
          _ = (C * (t / s)) * (t / s) ^ m := by rw [pow_succ']; ring
      have htsum_le : ‖∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖ ≤ 2 * C / s * t := by
        have h1 := le_trans (norm_tsum_le_tsum_norm hsnorm) (hsnorm.tsum_le_tsum hterm_le hgeom)
        rw [tsum_mul_left,
          tsum_geometric_of_lt_one (div_nonneg ht.le hs.le) (by linarith)] at h1
        have hfrac : (1 - t / s)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc ‖∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖
            ≤ (C * (t / s)) * (1 - t / s)⁻¹ := h1
          _ ≤ (C * (t / s)) * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = 2 * C / s * t := by ring
      calc ‖a n‖ = ‖((t : ℂ) ^ n)⁻¹ * F (t : ℂ) -
              ∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖ := by rw [heq]
        _ ≤ ‖((t : ℂ) ^ n)⁻¹ * F (t : ℂ)‖ +
              ‖∑' m : ℕ, a (n + (m + 1)) * (t : ℂ) ^ (m + 1)‖ := norm_sub_le _ _
        _ ≤ K * t + 2 * C / s * t := add_le_add hF_bd htsum_le
        _ = (2 * C / s + K) * t := by ring
    by_contra hne
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
    have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
    set L : ℝ := 2 * C / s + K + 1
    have hL : 0 < L := by positivity
    let t := min (min (s / 2) 1 / 2) (‖a n‖ / (2 * L))
    have ht_pos : 0 < t := lt_min (half_pos (lt_min (half_pos hs) zero_lt_one)) (by positivity)
    have ht_lt : t < min (s / 2) 1 := lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self (lt_min (half_pos hs) zero_lt_one))
    have h1 := hbound t ht_pos ht_lt
    have h2 : (2 * C / s + K) * t ≤ L * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have h3 : L * t ≤ ‖a n‖ / 2 := by
      calc L * t ≤ L * (‖a n‖ / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = ‖a n‖ / 2 := by field_simp [hL.ne']
    linarith

lemma powerSeries_coeff_eq {c d : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ q : ℂ, ‖q‖ < r →
      ∃ v : ℂ, HasSum (fun n : ℕ => c n * q ^ n) v ∧ HasSum (fun n : ℕ => d n * q ^ n) v) :
    ∀ n : ℕ, c n = d n := by
  intro n
  have hsub : ∀ q : ℂ, ‖q‖ < r → HasSum (fun k : ℕ => (c k - d k) * q ^ k) 0 := by
    intro q hq
    obtain ⟨v, hv1, hv2⟩ := h q hq
    simpa [sub_mul] using hv1.sub hv2
  exact sub_eq_zero.mp (powerSeries_coeff_eq_zero_of_bound (F := fun _ => 0) (K := 0) (M := n)
    hr le_rfl hsub (fun _ _ => by simp) n le_rfl)

lemma powerSeries_coeff_zero {c : ℕ → ℂ} {r : ℝ} {H : ℂ → ℂ} (hr : 0 < r)
    (hc : ∀ q : ℂ, ‖q‖ < r → HasSum (fun n : ℕ => c n * q ^ n) (H q)) :
    c 0 = H 0 := by
  have h0 := hc 0 (by simpa using hr)
  have h0' : HasSum (fun n : ℕ => c n * (0 : ℂ) ^ n) (c 0) := by
    have : (fun n : ℕ => c n * (0 : ℂ) ^ n) = fun n => if n = 0 then c 0 else 0 := by
      ext n; cases n <;> simp
    rw [this]; exact hasSum_ite_eq 0 (c 0)
  exact h0'.unique h0

lemma hasPowerSeriesIn_continuousAt {S : Subring ℂ} {H : ℂ → ℂ} (h : HasPowerSeriesIn S H) :
    ContinuousAt H 0 := by
  obtain ⟨c, r, hr, _, hc⟩ := h
  set s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  have hs_lt : s < r := half_lt_self hr
  have hsc :=
    (hc (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs_lt)).summable
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_summable_pow hs hsc
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min (s / 2) (ε * s / (4 * (C + 1)))
  have hδ : 0 < δ := lt_min (half_pos hs) (by positivity)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  rw [dist_zero_right] at hq
  have hqs2 : ‖q‖ < s / 2 := lt_of_lt_of_le hq (min_le_left _ _)
  have hqs : ‖q‖ < s := lt_trans hqs2 (half_lt_self hs)
  have hqr : ‖q‖ < r := lt_trans hqs hs_lt
  have hsum := (hasSum_nat_add_iff' 1).mpr (hc q hqr)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hsum
  have hc0 : c 0 = H 0 := powerSeries_coeff_zero hr hc
  rw [hc0] at hsum
  have hsnorm : Summable (fun m : ℕ => ‖c (m + 1) * q ^ (m + 1)‖) :=
    (summable_nat_add_iff 1).mpr (summable_norm_of_summable_pow hs hsc hqs)
  have hqdiv : ‖q‖ / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => (C * (‖q‖ / s)) * (‖q‖ / s) ^ m) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hs.le) (by linarith)).mul_left _
  have hterm_le : ∀ m : ℕ, ‖c (m + 1) * q ^ (m + 1)‖ ≤ (C * (‖q‖ / s)) * (‖q‖ / s) ^ m := by
    intro m
    rw [norm_mul, norm_pow]
    have hs0 : s ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hs.ne'
    calc ‖c (m + 1)‖ * ‖q‖ ^ (m + 1)
        = ‖c (m + 1)‖ * (s * (‖q‖ / s)) ^ (m + 1) := by rw [mul_div_cancel₀ _ hs.ne']
      _ = (‖c (m + 1)‖ * s ^ (m + 1)) * (‖q‖ / s) ^ (m + 1) := by rw [mul_pow, mul_assoc]
      _ ≤ C * (‖q‖ / s) ^ (m + 1) := mul_le_mul_of_nonneg_right (hC (m + 1)) (by positivity)
      _ = (C * (‖q‖ / s)) * (‖q‖ / s) ^ m := by rw [pow_succ']; ring
  rw [dist_eq_norm, ← hsum.tsum_eq]
  have h1 := le_trans (norm_tsum_le_tsum_norm hsnorm) (hsnorm.tsum_le_tsum hterm_le hgeom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg (norm_nonneg _) hs.le)
    (by linarith)] at h1
  have hfrac : (1 - ‖q‖ / s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ‖∑' m : ℕ, c (m + 1) * q ^ (m + 1)‖ ≤ 2 * (C + 1) * (‖q‖ / s) := by
    calc ‖∑' m : ℕ, c (m + 1) * q ^ (m + 1)‖ ≤ (C * (‖q‖ / s)) * (1 - ‖q‖ / s)⁻¹ := h1
      _ ≤ (C * (‖q‖ / s)) * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ ((C + 1) * (‖q‖ / s)) * 2 := by gcongr; linarith
      _ = 2 * (C + 1) * (‖q‖ / s) := by ring
  have hq2 : ‖q‖ < ε * s / (4 * (C + 1)) := lt_of_lt_of_le hq (min_le_right _ _)
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  have h3 : 2 * (C + 1) * (‖q‖ / s) < ε / 2 := by
    have : ‖q‖ / s < ε / (4 * (C + 1)) := by
      rw [div_lt_iff₀ hs]
      calc ‖q‖ < ε * s / (4 * (C + 1)) := hq2
        _ = ε / (4 * (C + 1)) * s := by ring
    calc 2 * (C + 1) * (‖q‖ / s) < 2 * (C + 1) * (ε / (4 * (C + 1))) :=
          mul_lt_mul_of_pos_left this (by positivity)
      _ = ε / 2 := by field_simp [hC1.ne']; ring
  linarith

lemma hasSum_cauchy_mul {f g : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hnf : Summable fun n => ‖f n‖) (hng : Summable fun n => ‖g n‖) :
    HasSum (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) (a * b) := by
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hnf hf.summable hng hg.summable
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnf hng
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  have h1 := hs.hasSum
  rw [← htsum] at h1
  refine h1.congr_fun fun n => ?_
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm

lemma hasPowerSeriesIn_const {S : Subring ℂ} {a : ℂ} (ha : a ∈ S) :
    HasPowerSeriesIn S (fun _ => a) :=
  ⟨fun n => if n = 0 then a else 0, 1, zero_lt_one,
    fun n => by dsimp only; split_ifs; exacts [ha, S.zero_mem],
    fun q _ => by
      dsimp only
      have : (fun n : ℕ => (if n = 0 then a else 0) * q ^ n) =
          fun n => if n = 0 then a else 0 := by ext n; cases n <;> simp
      rw [this]; exact hasSum_ite_eq 0 a⟩

lemma hasPowerSeriesIn_id {S : Subring ℂ} : HasPowerSeriesIn S (fun q => q) :=
  ⟨fun n => if n = 1 then 1 else 0, 1, zero_lt_one,
    fun n => by dsimp only; split_ifs; exacts [S.one_mem, S.zero_mem],
    fun q _ => by
      dsimp only
      have : (fun n : ℕ => (if n = 1 then (1 : ℂ) else 0) * q ^ n) =
          fun n => if n = 1 then q else 0 := by
        ext n; by_cases h : n = 1 <;> simp [h]
      rw [this]; exact hasSum_ite_eq 1 q⟩

lemma hasPowerSeriesIn_add {S : Subring ℂ} {H₁ H₂ : ℂ → ℂ}
    (h₁ : HasPowerSeriesIn S H₁) (h₂ : HasPowerSeriesIn S H₂) :
    HasPowerSeriesIn S (fun q => H₁ q + H₂ q) := by
  obtain ⟨c, r₁, hr₁, hcS, hc⟩ := h₁
  obtain ⟨d, r₂, hr₂, hdS, hd⟩ := h₂
  refine ⟨fun n => c n + d n, min r₁ r₂, lt_min hr₁ hr₂,
    fun n => S.add_mem (hcS n) (hdS n), fun q hq => ?_⟩
  simpa [add_mul] using (hc q (lt_of_lt_of_le hq (min_le_left _ _))).add
    (hd q (lt_of_lt_of_le hq (min_le_right _ _)))

lemma hasPowerSeriesIn_sub {S : Subring ℂ} {H₁ H₂ : ℂ → ℂ}
    (h₁ : HasPowerSeriesIn S H₁) (h₂ : HasPowerSeriesIn S H₂) :
    HasPowerSeriesIn S (fun q => H₁ q - H₂ q) := by
  obtain ⟨c, r₁, hr₁, hcS, hc⟩ := h₁
  obtain ⟨d, r₂, hr₂, hdS, hd⟩ := h₂
  refine ⟨fun n => c n - d n, min r₁ r₂, lt_min hr₁ hr₂,
    fun n => S.sub_mem (hcS n) (hdS n), fun q hq => ?_⟩
  simpa [sub_mul] using (hc q (lt_of_lt_of_le hq (min_le_left _ _))).sub
    (hd q (lt_of_lt_of_le hq (min_le_right _ _)))

lemma hasPowerSeriesIn_neg {S : Subring ℂ} {H : ℂ → ℂ} (h : HasPowerSeriesIn S H) :
    HasPowerSeriesIn S (fun q => -H q) := by
  obtain ⟨c, r, hr, hcS, hc⟩ := h
  refine ⟨fun n => -c n, r, hr, fun n => S.neg_mem (hcS n), fun q hq => ?_⟩
  simpa [neg_mul] using (hc q hq).neg

lemma hasPowerSeriesIn_const_mul {S : Subring ℂ} {a : ℂ} (ha : a ∈ S) {H : ℂ → ℂ}
    (h : HasPowerSeriesIn S H) : HasPowerSeriesIn S (fun q => a * H q) := by
  obtain ⟨c, r, hr, hcS, hc⟩ := h
  refine ⟨fun n => a * c n, r, hr, fun n => S.mul_mem ha (hcS n), fun q hq => ?_⟩
  simpa [mul_assoc] using (hc q hq).mul_left a

lemma hasPowerSeriesIn_mul {S : Subring ℂ} {H₁ H₂ : ℂ → ℂ}
    (h₁ : HasPowerSeriesIn S H₁) (h₂ : HasPowerSeriesIn S H₂) :
    HasPowerSeriesIn S (fun q => H₁ q * H₂ q) := by
  obtain ⟨c, r₁, hr₁, hcS, hc⟩ := h₁
  obtain ⟨d, r₂, hr₂, hdS, hd⟩ := h₂
  set s : ℝ := min r₁ r₂ / 2
  have hs : 0 < s := half_pos (lt_min hr₁ hr₂)
  have hs₁ : s < r₁ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)
  have hs₂ : s < r₂ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _)
  refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), c k * d (n - k), s, hs,
    fun n => S.sum_mem fun k _ => S.mul_mem (hcS k) (hdS (n - k)), fun q hq => ?_⟩
  have h1 := hc q (lt_trans hq hs₁)
  have h2 := hd q (lt_trans hq hs₂)
  have hn1 := summable_norm_of_summable_pow hs
    (hc (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs₁)).summable hq
  have hn2 := summable_norm_of_summable_pow hs
    (hd (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs₂)).summable hq
  refine (hasSum_cauchy_mul h1 h2 hn1 hn2).congr_fun fun n => ?_
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc c k * d (n - k) * q ^ n
      = c k * d (n - k) * q ^ (k + (n - k)) := by rw [Nat.add_sub_of_le hkn]
    _ = c k * d (n - k) * (q ^ k * q ^ (n - k)) := by rw [pow_add]
    _ = (c k * q ^ k) * (d (n - k) * q ^ (n - k)) := by ring

lemma hasPowerSeriesIn_pow {S : Subring ℂ} {H : ℂ → ℂ} (h : HasPowerSeriesIn S H) (k : ℕ) :
    HasPowerSeriesIn S (fun q => H q ^ k) := by
  induction k with
  | zero => simpa using hasPowerSeriesIn_const S.one_mem
  | succ k ih => simpa [pow_succ] using hasPowerSeriesIn_mul ih h

lemma hasPowerSeriesIn_finset_prod {ι : Type*} {S : Subring ℂ} (s : Finset ι)
    {F : ι → ℂ → ℂ} (hF : ∀ i ∈ s, HasPowerSeriesIn S (F i)) :
    HasPowerSeriesIn S (fun q => ∏ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowerSeriesIn_const S.one_mem
  | insert a s ha ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using hasPowerSeriesIn_mul ha' hs'

lemma hasPowerSeriesIn_comp_smul_pow {S : Subring ℂ} {H : ℂ → ℂ} (h : HasPowerSeriesIn S H)
    {a : ℂ} (ha : a ∈ S) {d : ℕ} (hd : 0 < d) :
    HasPowerSeriesIn S (fun q => H (a * q ^ d)) := by
  obtain ⟨c, r, hr, hcS, hc⟩ := h
  let r' : ℝ := min (1 / 2) (r / (2 * (‖a‖ + 1)))
  have hr' : 0 < r' := lt_min (by norm_num) (by positivity)
  refine ⟨fun n => if d ∣ n then c (n / d) * a ^ (n / d) else 0, r', hr', ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs
    · exact S.mul_mem (hcS _) (S.pow_mem ha _)
    · exact S.zero_mem
  · intro q hq
    dsimp only
    have hq1 : ‖q‖ ≤ 1 := by have := lt_of_lt_of_le hq (min_le_left _ _); linarith
    have hq_pow : ‖q‖ ^ d ≤ ‖q‖ := by
      rcases d with _ | d
      · omega
      · calc ‖q‖ ^ (d + 1) = ‖q‖ * ‖q‖ ^ d := by rw [pow_succ']
          _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq1) (norm_nonneg _)
          _ = ‖q‖ := mul_one _
    have haq : ‖a * q ^ d‖ < r := by
      rw [norm_mul, norm_pow]
      have hq2 : ‖q‖ < r / (2 * (‖a‖ + 1)) := lt_of_lt_of_le hq (min_le_right _ _)
      have hden : (0 : ℝ) < ‖a‖ + 1 := by positivity
      calc ‖a‖ * ‖q‖ ^ d ≤ ‖a‖ * ‖q‖ := mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
        _ ≤ (‖a‖ + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖a‖ + 1) * (r / (2 * (‖a‖ + 1))) := mul_lt_mul_of_pos_left hq2 hden
        _ = r / 2 := by field_simp [hden.ne']
        _ < r := half_lt_self hr
    have hbase := hc (a * q ^ d) haq
    have hinj : Function.Injective (fun m : ℕ => d * m) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
    rw [← hinj.hasSum_iff (f :=
      fun n : ℕ => (if d ∣ n then c (n / d) * a ^ (n / d) else 0) * q ^ n)]
    · refine hbase.congr_fun fun m => ?_
      change (if d ∣ d * m then c (d * m / d) * a ^ (d * m / d) else 0) * q ^ (d * m) =
        c m * (a * q ^ d) ^ m
      have hdiv : d ∣ d * m := ⟨m, rfl⟩
      rw [if_pos hdiv, Nat.mul_div_right _ hd, mul_pow, ← pow_mul]
      ring
    · intro n hn
      have hndiv : ¬ d ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
      simp [hndiv]

lemma hasPowerSeriesIn_mono {S T : Subring ℂ} (hST : S ≤ T) {H : ℂ → ℂ}
    (h : HasPowerSeriesIn S H) : HasPowerSeriesIn T H := by
  obtain ⟨c, r, hr, hcS, hc⟩ := h
  exact ⟨c, r, hr, fun n => hST (hcS n), hc⟩

lemma hasPowerSeriesIn_of_analyticAt {H : ℂ → ℂ} (hA : AnalyticAt ℂ H 0) :
    ∃ (c : ℕ → ℂ) (r : ℝ), 0 < r ∧ ∀ q : ℂ, ‖q‖ < r → HasSum (fun n : ℕ => c n * q ^ n) (H q) := by
  obtain ⟨p, r_p, hpr⟩ := hA
  have hre : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < r_p := by
    by_cases htop : r_p = ⊤
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < r_p.toReal := ENNReal.toReal_pos hpr.r_pos.ne' htop
      refine ⟨r_p.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (r_p.toReal / 2) < ENNReal.ofReal r_p.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = r_p := ENNReal.ofReal_toReal htop
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hre
  refine ⟨fun n => p.coeff n, r₀, hr₀, fun q hq => ?_⟩
  have hmem : q ∈ Metric.eball (0 : ℂ) r_p := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hq) hr₀_lt
  have hs := hpr.hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun n => ?_
  dsimp only
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

lemma hasPowerSeriesIn_inv_of_eval_zero_eq_one {S : Subring ℂ} {H : ℂ → ℂ}
    (hH : HasPowerSeriesIn S H) (hA : AnalyticAt ℂ H 0) (h0 : H 0 = 1) :
    HasPowerSeriesIn S (fun q => (H q)⁻¹) := by
  have hAinv : AnalyticAt ℂ (fun q => (H q)⁻¹) 0 := hA.inv (by rw [h0]; exact one_ne_zero)
  obtain ⟨v, r₁, hr₁, hv⟩ := hasPowerSeriesIn_of_analyticAt hAinv
  obtain ⟨d, r₂, hr₂, hdS, hd⟩ := hH
  have hd0 : d 0 = 1 := by rw [powerSeries_coeff_zero hr₂ hd, h0]
  set s : ℝ := min r₁ r₂ / 2
  have hs : 0 < s := half_pos (lt_min hr₁ hr₂)
  have hs₁ : s < r₁ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)
  have hs₂ : s < r₂ := lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _)
  have hne_ev : ∀ᶠ q in 𝓝 (0 : ℂ), H q ≠ 0 :=
    hA.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero)
  rw [Metric.eventually_nhds_iff] at hne_ev
  obtain ⟨δ, hδ, hδ_ne⟩ := hne_ev
  set s' : ℝ := min s δ
  have hs' : 0 < s' := lt_min hs hδ
  have hmul_eq : ∀ q : ℂ, ‖q‖ < s' →
      HasSum (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), v k * d (n - k)) * q ^ n) 1 := by
    intro q hq
    have hqs : ‖q‖ < s := lt_of_lt_of_le hq (min_le_left _ _)
    have hqδ : ‖q‖ < δ := lt_of_lt_of_le hq (min_le_right _ _)
    have hne : H q ≠ 0 := hδ_ne (by simpa [dist_zero_right] using hqδ)
    have h1 := hv q (lt_trans hqs hs₁)
    have h2 := hd q (lt_trans hqs hs₂)
    have hn1 := summable_norm_of_summable_pow hs
      (hv (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs₁)).summable hqs
    have hn2 := summable_norm_of_summable_pow hs
      (hd (s : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs₂)).summable hqs
    have hp := hasSum_cauchy_mul h1 h2 hn1 hn2
    rw [inv_mul_cancel₀ hne] at hp
    refine hp.congr_fun fun n => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc v k * d (n - k) * q ^ n
        = v k * d (n - k) * q ^ (k + (n - k)) := by rw [Nat.add_sub_of_le hkn]
      _ = v k * d (n - k) * (q ^ k * q ^ (n - k)) := by rw [pow_add]
      _ = (v k * q ^ k) * (d (n - k) * q ^ (n - k)) := by ring
  have hcoeff_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), v k * d (n - k) =
      if n = 0 then 1 else 0 := by
    refine powerSeries_coeff_eq hs' fun q hq => ⟨1, hmul_eq q hq, ?_⟩
    have : (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) * q ^ n) =
        fun n => if n = 0 then 1 else 0 := by ext n; cases n <;> simp
    rw [this]; exact hasSum_ite_eq 0 1
  have hvS : ∀ n : ℕ, v n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | m
      · have h0' := hcoeff_eq 0
        simp [hd0] at h0'
        rw [h0']; exact S.one_mem
      · have hm := hcoeff_eq (m + 1)
        rw [if_neg (Nat.succ_ne_zero m), Finset.sum_range_succ, Nat.sub_self, hd0, mul_one] at hm
        have hvm : v (m + 1) = -∑ k ∈ Finset.range (m + 1), v k * d (m + 1 - k) := by
          linear_combination hm
        rw [hvm]
        exact S.neg_mem (S.sum_mem fun k hk =>
          S.mul_mem (ih k (Finset.mem_range.mp hk)) (hdS _))
  exact ⟨v, r₁, hr₁, hvS, hv⟩

lemma hasPowerSeriesIn_div_of_eval_zero_eq_one {S : Subring ℂ} {H₁ H₂ : ℂ → ℂ}
    (h₁ : HasPowerSeriesIn S H₁) (h₂ : HasPowerSeriesIn S H₂) (hA₂ : AnalyticAt ℂ H₂ 0)
    (h0 : H₂ 0 = 1) :
    HasPowerSeriesIn S (fun q => H₁ q / H₂ q) := by
  simpa [div_eq_mul_inv] using hasPowerSeriesIn_mul h₁
    (hasPowerSeriesIn_inv_of_eval_zero_eq_one h₂ hA₂ h0)

lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + u i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hsplit : (1 + u a) * (∏ i ∈ s, (1 + u i)) - 1 =
        (1 + u a) * ((∏ i ∈ s, (1 + u i)) - 1) + u a := by ring
    rw [hsplit]
    have h1 : ‖1 + u a‖ ≤ 1 + ‖u a‖ := by simpa using norm_add_le (1 : ℂ) (u a)
    have h2 : 1 + ‖u a‖ ≤ Real.exp ‖u a‖ := by linarith [Real.add_one_le_exp ‖u a‖]
    have h3 : 0 ≤ Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
      have : 1 ≤ Real.exp (∑ i ∈ s, ‖u i‖) :=
        Real.one_le_exp (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      linarith
    calc ‖(1 + u a) * ((∏ i ∈ s, (1 + u i)) - 1) + u a‖
        ≤ ‖(1 + u a) * ((∏ i ∈ s, (1 + u i)) - 1)‖ + ‖u a‖ := norm_add_le _ _
      _ = ‖1 + u a‖ * ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a‖ := by rw [norm_mul]
      _ ≤ (1 + ‖u a‖) * (Real.exp (∑ i ∈ s, ‖u i‖) - 1) + ‖u a‖ := by gcongr
      _ = (1 + ‖u a‖) * Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by ring
      _ ≤ Real.exp ‖u a‖ * Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
          have : 0 ≤ Real.exp (∑ i ∈ s, ‖u i‖) := Real.exp_nonneg _
          nlinarith

lemma norm_one_sub_pow_sub_one_le (k : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) ^ k - 1‖ ≤ ((2 : ℝ) ^ k - 1) * ‖w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (1 - w) ^ (k + 1) - 1 = (1 - w) * ((1 - w) ^ k - 1) - w := by ring
    rw [hsplit]
    have h1 : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by simp
        _ ≤ 2 := by linarith
    calc ‖(1 - w) * ((1 - w) ^ k - 1) - w‖
        ≤ ‖(1 - w) * ((1 - w) ^ k - 1)‖ + ‖w‖ := norm_sub_le _ _
      _ = ‖1 - w‖ * ‖(1 - w) ^ k - 1‖ + ‖w‖ := by rw [norm_mul]
      _ ≤ 2 * (((2 : ℝ) ^ k - 1) * ‖w‖) + ‖w‖ := by
          have := mul_le_mul h1 ih (norm_nonneg _) (by norm_num); linarith
      _ = ((2 : ℝ) ^ (k + 1) - 1) * ‖w‖ := by rw [pow_succ']; ring

lemma tprod_tail_sub_one_le (k N : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / (4 * (2 : ℝ) ^ k)) :
    ‖(∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - 1‖ ≤
      Real.exp 1 * (2 * (2 : ℝ) ^ k) * ‖q‖ ^ (N + 1) := by
  have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hq_half : ‖q‖ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (2 : ℝ) ^ k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_trans hq h1
  have hq_lt1 : ‖q‖ < 1 := by linarith
  have hmT1 : Multipliable (fun n : ℕ => 1 - q ^ (n + (N + 1) + 1)) := by
    apply multipliable_one_add_of_summable (f := fun n => -q ^ (n + (N + 1) + 1))
    simpa [add_assoc] using (summable_nat_add_iff (N + 2)).mpr
      (summable_geometric_of_lt_one (norm_nonneg _) hq_lt1)
  have hmT : Multipliable (fun n : ℕ => (1 - q ^ (n + (N + 1) + 1)) ^ k) := hmT1.pow k
  let u : ℕ → ℂ := fun n => (1 - q ^ (n + (N + 1) + 1)) ^ k - 1
  have hu_le : ∀ n : ℕ, ‖u n‖ ≤ (2 : ℝ) ^ k * ‖q‖ ^ (N + 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hw : ‖q ^ (n + (N + 1) + 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq_lt1.le
    have h1 := norm_one_sub_pow_sub_one_le k hw
    have h1' : ‖u n‖ ≤ ((2 : ℝ) ^ k - 1) * (‖q‖ ^ (N + 2) * ‖q‖ ^ n) := by
      have hpow_eq : ‖q ^ (n + (N + 1) + 1)‖ = ‖q‖ ^ (N + 2) * ‖q‖ ^ n := by
        rw [norm_pow, show n + (N + 1) + 1 = (N + 2) + n by omega, pow_add]
      rw [hpow_eq] at h1
      exact h1
    have h2 : ‖q‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hq_half n
    calc ‖u n‖ ≤ ((2 : ℝ) ^ k - 1) * (‖q‖ ^ (N + 2) * ‖q‖ ^ n) := h1'
      _ ≤ (2 : ℝ) ^ k * (‖q‖ ^ (N + 2) * (1 / 2 : ℝ) ^ n) := by
          have : 0 ≤ (2 : ℝ) ^ k - 1 := by linarith
          have : 0 ≤ ‖q‖ ^ (N + 2) := by positivity
          gcongr; linarith
      _ = (2 : ℝ) ^ k * ‖q‖ ^ (N + 2) * (1 / 2 : ℝ) ^ n := by ring
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ) ^ k * ‖q‖ ^ (N + 2)) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hu_sum : Summable (fun n : ℕ => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_le hgeom
  have hu_tsum_le : ∑' n : ℕ, ‖u n‖ ≤ 2 * (2 : ℝ) ^ k * ‖q‖ ^ (N + 2) := by
    have h1 := hu_sum.tsum_le_tsum hu_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
    linarith
  have hT_sub_le : ‖(∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - 1‖ ≤
      Real.exp (∑' n : ℕ, ‖u n‖) - 1 := by
    have hhp : HasProd (fun n : ℕ => 1 + u n) (∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) :=
      hmT.hasProd.congr_fun fun n => by simp [u]
    exact le_of_tendsto_of_tendsto
      ((continuous_norm.tendsto _).comp (hhp.sub tendsto_const_nhds))
      (((Real.continuous_exp.tendsto _).comp hu_sum.hasSum).sub tendsto_const_nhds)
      (Eventually.of_forall fun s => norm_finset_prod_one_add_sub_one_le s u)
  have hq_pow : ‖q‖ ^ (N + 2) ≤ ‖q‖ := by
    rw [pow_succ']
    calc ‖q‖ * ‖q‖ ^ (N + 1) ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) hq_lt1.le) (norm_nonneg _)
      _ = ‖q‖ := mul_one _
  have hu_le_one : ∑' n : ℕ, ‖u n‖ ≤ 1 := by
    calc ∑' n : ℕ, ‖u n‖ ≤ 2 * (2 : ℝ) ^ k * ‖q‖ ^ (N + 2) := hu_tsum_le
      _ ≤ 2 * (2 : ℝ) ^ k * ‖q‖ := mul_le_mul_of_nonneg_left hq_pow (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ k * (1 / (4 * (2 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  have hexp_le : Real.exp (∑' n : ℕ, ‖u n‖) - 1 ≤ Real.exp 1 * (∑' n : ℕ, ‖u n‖) := by
    set x := ∑' n : ℕ, ‖u n‖
    have hx0 : 0 ≤ x := tsum_nonneg fun _ => norm_nonneg _
    have h1 : (1 - x) * Real.exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 1 - x ≤ Real.exp (-x) by
        linarith [Real.add_one_le_exp (-x)]) (Real.exp_nonneg x)
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at this
    have h2 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le_one
    nlinarith
  have hq_pow_le : ‖q‖ ^ (N + 2) ≤ ‖q‖ ^ (N + 1) := by
    rw [pow_succ]
    calc ‖q‖ ^ (N + 1) * ‖q‖ ≤ ‖q‖ ^ (N + 1) * 1 :=
          mul_le_mul_of_nonneg_left hq_lt1.le (by positivity)
      _ = ‖q‖ ^ (N + 1) := mul_one _
  calc ‖(∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - 1‖
      ≤ Real.exp (∑' n : ℕ, ‖u n‖) - 1 := hT_sub_le
    _ ≤ Real.exp 1 * (∑' n : ℕ, ‖u n‖) := hexp_le
    _ ≤ Real.exp 1 * (2 * (2 : ℝ) ^ k * ‖q‖ ^ (N + 2)) :=
        mul_le_mul_of_nonneg_left hu_tsum_le (Real.exp_nonneg _)
    _ ≤ Real.exp 1 * (2 * (2 : ℝ) ^ k * ‖q‖ ^ (N + 1)) := by gcongr
    _ = Real.exp 1 * (2 * (2 : ℝ) ^ k) * ‖q‖ ^ (N + 1) := by ring

lemma hasPowerSeriesIn_tprod_one_sub_pow (k : ℕ) :
    HasPowerSeriesIn (⊥ : Subring ℂ) (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1)) ^ k) := by
  let g : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - q ^ (n + 1)) ^ k
  have hA : AnalyticAt ℂ g 0 :=
    ((ModularForm.differentiableOn_tprod_one_sub_pow_pow k).analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)
  obtain ⟨c, r, hr, hc⟩ := hasPowerSeriesIn_of_analyticAt hA
  have hc_int : ∀ N : ℕ, c N ∈ (⊥ : Subring ℂ) := by
    intro N
    let P : ℂ → ℂ := fun q => ∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 1)) ^ k
    have hP_in : HasPowerSeriesIn (⊥ : Subring ℂ) P :=
      hasPowerSeriesIn_finset_prod (Finset.range (N + 1)) fun n _ =>
        hasPowerSeriesIn_pow (hasPowerSeriesIn_sub
          (hasPowerSeriesIn_const (⊥ : Subring ℂ).one_mem)
          (hasPowerSeriesIn_pow hasPowerSeriesIn_id (n + 1))) k
    obtain ⟨p, rp, hrp, hpS, hp⟩ := hP_in
    set r₀ : ℝ := min (min r rp) (1 / (4 * (2 : ℝ) ^ k))
    have hr₀ : 0 < r₀ := lt_min (lt_min hr hrp) (by positivity)
    set K : ℝ := (2 : ℝ) ^ (k * (N + 1)) * (Real.exp 1 * (2 * (2 : ℝ) ^ k))
    have hbd : ∀ q : ℂ, ‖q‖ < r₀ → ‖g q - P q‖ ≤ K * ‖q‖ ^ (N + 1) := by
      intro q hq
      have hqr2 : ‖q‖ ≤ 1 / (4 * (2 : ℝ) ^ k) := le_trans hq.le (min_le_right _ _)
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hq_lt1 : ‖q‖ < 1 := by
        have h1 : 1 / (4 * (2 : ℝ) ^ k) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hmT1 : Multipliable (fun n : ℕ => 1 - q ^ (n + (N + 1) + 1)) := by
        apply multipliable_one_add_of_summable (f := fun n => -q ^ (n + (N + 1) + 1))
        simpa [add_assoc] using (summable_nat_add_iff (N + 2)).mpr
          (summable_geometric_of_lt_one (norm_nonneg _) hq_lt1)
      have hmT : Multipliable (fun n : ℕ => (1 - q ^ (n + (N + 1) + 1)) ^ k) := hmT1.pow k
      have hsplit : g q = P q * ∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k :=
        hmT.hasProd.prod_range_mul.tprod_eq
      have hP_le : ‖P q‖ ≤ (2 : ℝ) ^ (k * (N + 1)) := by
        change ‖∏ n ∈ Finset.range (N + 1), (1 - q ^ (n + 1)) ^ k‖ ≤ _
        rw [norm_prod]
        calc ∏ n ∈ Finset.range (N + 1), ‖(1 - q ^ (n + 1)) ^ k‖
            ≤ ∏ _n ∈ Finset.range (N + 1), (2 : ℝ) ^ k := by
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => ?_
              rw [norm_pow]
              have h1 : ‖1 - q ^ (n + 1)‖ ≤ 2 := by
                calc ‖1 - q ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
                  _ = 1 + ‖q‖ ^ (n + 1) := by simp
                  _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq_lt1.le
                  _ = 2 := by norm_num
              exact pow_le_pow_left₀ (norm_nonneg _) h1 k
          _ = ((2 : ℝ) ^ k) ^ (N + 1) := by simp
          _ = (2 : ℝ) ^ (k * (N + 1)) := by rw [← pow_mul]
      rw [hsplit, show P q * (∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - P q =
        P q * ((∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - 1) by ring, norm_mul]
      calc ‖P q‖ * ‖(∏' n : ℕ, (1 - q ^ (n + (N + 1) + 1)) ^ k) - 1‖
          ≤ (2 : ℝ) ^ (k * (N + 1)) * (Real.exp 1 * (2 * (2 : ℝ) ^ k) * ‖q‖ ^ (N + 1)) :=
            mul_le_mul hP_le (tprod_tail_sub_one_le k N hqr2) (norm_nonneg _) (by positivity)
        _ = K * ‖q‖ ^ (N + 1) := by simp only [K]; ring
    have hdiff_eq : ∀ q : ℂ, ‖q‖ < r₀ →
        HasSum (fun m : ℕ => (c m - p m) * q ^ m) (g q - P q) := by
      intro q hq
      have h1 := hc q (lt_of_lt_of_le hq (le_trans (min_le_left _ _) (min_le_left _ _)))
      have h2 := hp q (lt_of_lt_of_le hq (le_trans (min_le_left _ _) (min_le_right _ _)))
      simpa [sub_mul] using h1.sub h2
    have hzero := powerSeries_coeff_eq_zero_of_bound hr₀ (by positivity) hdiff_eq hbd N le_rfl
    rw [sub_eq_zero.mp hzero]
    exact hpS N
  exact ⟨c, r, hr, hc_int, hc⟩

lemma hasPowerSeriesIn_E4 :
    HasPowerSeriesIn (⊥ : Subring ℂ) (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) := by
  refine ⟨fun m => (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff m, 1, zero_lt_one, ?_, ?_⟩
  · intro m
    dsimp only
    have hm := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
    change (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff m = _ at hm
    rw [hm]
    split_ifs
    · exact (⊥ : Subring ℂ).one_mem
    · rw [E4_coeff_factor]
      exact (⊥ : Subring ℂ).mul_mem (natCast_mem (⊥ : Subring ℂ) 240)
        (natCast_mem (⊥ : Subring ℂ) _)
  · intro q hq
    have hper : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
    have hhol : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularFormClass.holo ModularForm.E₄
    have hbdd : IsBoundedAtImInfty (ModularForm.E₄ : ℍ → ℂ) :=
      ModularFormClass.bdd_at_infty ModularForm.E₄
    simpa [smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion_of_norm_lt zero_lt_one
      hper hhol hbdd hq

noncomputable def gJ (q : ℂ) : ℂ :=
  (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) q) ^ 3 / (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24)

lemma gJ_zero : gJ 0 = 1 := by
  have hE4_0 : cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) 0 = 1 := by
    have hper : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
    have hhol : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularFormClass.holo ModularForm.E₄
    have hbdd : IsBoundedAtImInfty (ModularForm.E₄ : ℍ → ℂ) :=
      ModularFormClass.bdd_at_infty ModularForm.E₄
    have hA : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hper hhol hbdd
    have hc0 := UpperHalfPlane.qExpansion_coeff_zero zero_lt_one hA hper
    have hE0 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    change (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff 0 = 1 at hE0
    rw [UpperHalfPlane.cuspFunction_apply_zero zero_lt_one hA hper, ← hc0, hE0]
  simp [gJ, hE4_0]

lemma hasPowerSeriesIn_gJ : HasPowerSeriesIn (⊥ : Subring ℂ) gJ := by
  have hprod_A : AnalyticAt ℂ (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24) 0 :=
    ((ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)
  exact hasPowerSeriesIn_div_of_eval_zero_eq_one
    (hasPowerSeriesIn_pow hasPowerSeriesIn_E4 3)
    (hasPowerSeriesIn_tprod_one_sub_pow 24) hprod_A (by simp)

lemma qParam_mul_jInv_eq_gJ (z : ℍ) : qParam 1 z * jInv z = gJ (qParam 1 z) := by
  have hper : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
  have hE4 : cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) (qParam 1 z) = ModularForm.E₄ z :=
    UpperHalfPlane.eq_cuspFunction z one_ne_zero hper
  have hΔ := ModularForm.discriminant_eq_q_prod z
  change ModularForm.discriminant z = qParam 1 z * ∏' n : ℕ, (1 - eta_q n z) ^ 24 at hΔ
  have hprod : ∏' n : ℕ, (1 - eta_q n z) ^ 24 = ∏' n : ℕ, (1 - (qParam 1 z) ^ (n + 1)) ^ 24 := by
    refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_pow]; simp [qParam]
  have hqne : qParam 1 z ≠ 0 := by simp only [qParam]; exact Complex.exp_ne_zero _
  have hΔne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hPne : ∏' n : ℕ, (1 - (qParam 1 z) ^ (n + 1)) ^ 24 ≠ 0 := by
    intro h0; rw [hprod, h0, mul_zero] at hΔ; exact hΔne hΔ
  simp only [jInv, gJ, hE4, hΔ, hprod]
  field_simp [hqne, hPne]

lemma isBoundedAtImInfty_of_tendsto {F : ℍ → ℂ} {L : ℂ} (h : Tendsto F atImInfty (𝓝 L)) :
    IsBoundedAtImInfty F := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖F z‖ ≤ ‖L‖ + 1 := by
    filter_upwards [h.eventually (Metric.ball_mem_nhds L zero_lt_one)] with z hz
    have hd : ‖F z - L‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc ‖F z‖ = ‖(F z - L) + L‖ := by ring_nf
      _ ≤ ‖F z - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ ‖L‖ + 1 := by linarith
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA⟩ := hev
  exact ⟨‖L‖ + 1, A, fun z hz => hA z.im hz z rfl⟩

lemma periodic_of_sl2z_invariant {F : ℍ → ℂ}
    (hinv : ∀ γ : SL(2, ℤ), ∀ z : ℍ, F (γ • z) = F z) :
    Function.Periodic (F ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    have hT : ModularGroup.T • ofComplex w = ofComplex (w + 1) := by
      ext
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw1]
      push_cast; ring
    simpa [Function.comp_def, hT] using hinv ModularGroup.T (ofComplex w)
  · have hw1 : ¬ 0 < (w + 1).im := by simpa using hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw1)]

lemma levelOne_holo_bdd_const {F : ℍ → ℂ}
    (hinv : ∀ γ : SL(2, ℤ), ∀ z : ℍ, F (γ • z) = F z)
    (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) :
    ∀ z : ℍ, F z = cuspFunction 1 F 0 := by
  have hper := periodic_of_sl2z_invariant hinv
  have hconst : Set.EqOn (cuspFunction 1 F) (Function.const ℂ (cuspFunction 1 F 0))
      (Metric.ball 0 1) := by
    refine Complex.eq_const_of_exists_le (fun q hq => ?_) (Real.exp_nonneg (-Real.pi)) ?_
      (fun q hq => ?_)
    · exact (UpperHalfPlane.differentiableAt_cuspFunction zero_lt_one hper hhol hbdd
        (mem_ball_zero_iff.mp hq)).differentiableWithinAt
    · simp [Real.pi_pos]
    · simp only [Metric.mem_closedBall, dist_zero_right]
      rcases eq_or_ne q 0 with rfl | hq'
      · refine ⟨0, by simpa only [norm_zero] using Real.exp_nonneg _, le_rfl⟩
      · let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
          Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one
            (mem_ball_zero_iff.mp hq) hq'⟩
        obtain ⟨γ, hγ, _⟩ := ModularGroup.exists_one_half_le_im_smul_and_norm_denom_le τ
        refine ⟨qParam 1 ((γ • τ : ℍ) : ℂ), Function.Periodic.norm_qParam_le_of_one_half_le_im hγ,
          ?_⟩
        rw [UpperHalfPlane.eq_cuspFunction (γ • τ) one_ne_zero hper, hinv γ τ]
        have hqτ : qParam 1 τ = q := Function.Periodic.qParam_right_inv one_ne_zero hq'
        rw [← hqτ, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper]
  intro z
  have hQ : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; simpa using UpperHalfPlane.norm_qParam_lt_one 1 z
  rw [← UpperHalfPlane.eq_cuspFunction z one_ne_zero hper]
  exact hconst hQ

lemma exists_poly_in_j_of_period_one {S : Subring ℂ} :
    ∀ (L : ℕ) (F : ℍ → ℂ) (G : ℂ → ℂ),
      (∀ γ : SL(2, ℤ), ∀ z : ℍ, F (γ • z) = F z) →
      MDiff F →
      HasPowerSeriesIn S G →
      (∀ z : ℍ, (qParam 1 z) ^ L * F z = G (qParam 1 z)) →
      ∃ P : Polynomial ℂ, (∀ k, P.coeff k ∈ S) ∧ ∀ z : ℍ, F z = P.eval (jInv z) := by
  intro L
  induction L with
  | zero =>
    intro F G hinv hhol hGS hFG
    have hFG' : ∀ z : ℍ, F z = G (qParam 1 z) := fun z => by simpa using hFG z
    have hlim : Tendsto F atImInfty (𝓝 (G 0)) :=
      ((hasPowerSeriesIn_continuousAt hGS).tendsto.comp
        (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)).congr fun z => (hFG' z).symm
    have hbdd : IsBoundedAtImInfty F := isBoundedAtImInfty_of_tendsto hlim
    have hconst := levelOne_holo_bdd_const hinv hhol hbdd
    have hper := periodic_of_sl2z_invariant hinv
    have hc0_eq : cuspFunction 1 F 0 = G 0 := by
      have hA := UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hper hhol hbdd
      rw [UpperHalfPlane.cuspFunction_apply_zero zero_lt_one hA hper]
      exact hlim.limUnder_eq
    have hG0_mem : G 0 ∈ S := by
      obtain ⟨c, r, hr, hcS, hc⟩ := hGS
      rw [← powerSeries_coeff_zero hr hc]; exact hcS 0
    refine ⟨Polynomial.C (G 0), fun k => ?_, fun z => ?_⟩
    · rw [Polynomial.coeff_C]; split_ifs; exacts [hG0_mem, S.zero_mem]
    · rw [Polynomial.eval_C, hconst z, hc0_eq]
  | succ L ih =>
    intro F G hinv hhol hGS hFG
    obtain ⟨c, r, hr, hcS, hc⟩ := hGS
    have hG0_eq : G 0 = c 0 := (powerSeries_coeff_zero hr hc).symm
    set b : ℂ := c 0
    have hbS : b ∈ S := hcS 0
    let F' : ℍ → ℂ := fun z => F z - b * jInv z ^ (L + 1)
    have hinv' : ∀ γ : SL(2, ℤ), ∀ z : ℍ, F' (γ • z) = F' z := fun γ z => by
      change F (γ • z) - b * jInv (γ • z) ^ (L + 1) = F z - b * jInv z ^ (L + 1)
      rw [hinv γ z, jInv_sl2z_invariant γ z]
    have hhol' : MDiff F' := by
      rw [UpperHalfPlane.mdifferentiable_iff] at hhol ⊢
      have hj := UpperHalfPlane.mdifferentiable_iff.mp jInv_mdiff
      exact hhol.sub ((hj.pow (L + 1)).const_mul b)
    let W : ℂ → ℂ := fun q => G q - b * (gJ q) ^ (L + 1)
    have hWS : HasPowerSeriesIn S W :=
      hasPowerSeriesIn_sub ⟨c, r, hr, hcS, hc⟩
        (hasPowerSeriesIn_const_mul hbS
          (hasPowerSeriesIn_pow (hasPowerSeriesIn_mono bot_le hasPowerSeriesIn_gJ) (L + 1)))
    have hW0 : W 0 = 0 := by simp [W, hG0_eq, b, gJ_zero]
    obtain ⟨w, rw_, hrw, hwS, hw⟩ := hWS
    have hw0 : w 0 = 0 := by rw [powerSeries_coeff_zero hrw hw, hW0]
    let G' : ℂ → ℂ := fun q => if q = 0 then w 1 else W q / q
    have hG'S : HasPowerSeriesIn S G' := by
      refine ⟨fun n => w (n + 1), rw_, hrw, fun n => hwS (n + 1), fun q hq => ?_⟩
      by_cases hq0 : q = 0
      · subst hq0
        simp only [G', ↓reduceIte]
        have : (fun n : ℕ => w (n + 1) * (0 : ℂ) ^ n) = fun n => if n = 0 then w 1 else 0 := by
          ext n; cases n <;> simp
        rw [this]; exact hasSum_ite_eq 0 (w 1)
      · simp only [G', hq0, ↓reduceIte]
        have h1 := (hasSum_nat_add_iff' 1).mpr (hw q hq)
        simp only [Finset.range_one, Finset.sum_singleton, hw0, zero_mul, sub_zero] at h1
        have h2 := h1.mul_left q⁻¹
        rw [inv_mul_eq_div] at h2
        refine h2.congr_fun fun n => ?_
        rw [pow_succ']; field_simp [hq0]
    have hFG' : ∀ z : ℍ, (qParam 1 z) ^ L * F' z = G' (qParam 1 z) := by
      intro z
      have hqne : qParam 1 z ≠ 0 := by simp only [qParam]; exact Complex.exp_ne_zero _
      simp only [G', hqne, ↓reduceIte, W]
      have hW_eq : G (qParam 1 z) - b * gJ (qParam 1 z) ^ (L + 1) = (qParam 1 z) ^ (L + 1) * F' z :=
        by
        rw [← hFG z, ← qParam_mul_jInv_eq_gJ z]
        simp only [F', mul_pow]; ring
      rw [hW_eq, pow_succ]; field_simp [hqne]
    obtain ⟨P', hP'S, hP'eq⟩ := ih F' G' hinv' hhol' hG'S hFG'
    refine ⟨P' + Polynomial.C b * Polynomial.X ^ (L + 1), fun k => ?_, fun z => ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      refine S.add_mem (hP'S k) ?_
      split_ifs; exacts [hbS, S.zero_mem]
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, ← hP'eq z, F']; ring

lemma exists_poly_in_j_of_sl2z_laurent {S : Subring ℂ} {M K : ℕ} (hM : 0 < M)
    {F : ℍ → ℂ} {H : ℂ → ℂ}
    (hinv : ∀ γ : SL(2, ℤ), ∀ z : ℍ, F (γ • z) = F z)
    (hhol : MDiff F)
    (hHS : HasPowerSeriesIn S H)
    (hFH : ∀ z : ℍ, (qParam M z) ^ K * F z = H (qParam M z)) :
    ∃ P : Polynomial ℂ, (∀ k, P.coeff k ∈ S) ∧ ∀ z : ℍ, F z = P.eval (jInv z) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hqM_pow : ∀ z : ℍ, (qParam M z) ^ M = qParam 1 z := by
    intro z
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    push_cast
    field_simp [hMc]
  have hK_le : K ≤ M * K := Nat.le_mul_of_pos_left K hM
  let H₁ : ℂ → ℂ := fun u => u ^ (M * K - K) * H u
  have hH₁S : HasPowerSeriesIn S H₁ :=
    hasPowerSeriesIn_mul (hasPowerSeriesIn_pow hasPowerSeriesIn_id (M * K - K)) hHS
  have hFH₁ : ∀ z : ℍ, (qParam 1 z) ^ K * F z = H₁ (qParam M z) := by
    intro z
    rw [← hqM_pow z, ← pow_mul]
    have hexp : M * K = (M * K - K) + K := (Nat.sub_add_cancel hK_le).symm
    rw [hexp, pow_add, mul_assoc, hFH z]
  let F₁ : ℍ → ℂ := fun z => (qParam 1 z) ^ K * F z
  have hper₁ : Function.Periodic (F₁ ∘ ofComplex) 1 := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + 1).im := by simpa using hw
      have hT : ModularGroup.T • ofComplex w = ofComplex (w + 1) := by
        ext
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw1]
        push_cast; ring
      have hq1 : qParam 1 (ofComplex (w + 1)) = qParam 1 (ofComplex w) := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw]
        simp only [qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add,
          Complex.exp_two_pi_mul_I]
      have hF1 : F (ofComplex (w + 1)) = F (ofComplex w) := by
        rw [← hT]; exact hinv ModularGroup.T (ofComplex w)
      simp [F₁, hq1, hF1]
    · have hw1 : ¬ 0 < (w + 1).im := by simpa using hw
      simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw1)]
  have hhol₁ : MDiff F₁ := by
    rw [UpperHalfPlane.mdifferentiable_iff] at hhol ⊢
    have hq_diff : DifferentiableOn ℂ (fun w : ℂ =>
      (qParam 1 (ofComplex w)) ^ K) upperHalfPlaneSet := by
      refine DifferentiableOn.congr (f :=
        fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * w) ^ K)
        (((differentiable_id.const_mul _).cexp.pow K).differentiableOn) fun w hw => ?_
      simp [qParam, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact hq_diff.mul hhol
  have hlim₁ : Tendsto F₁ atImInfty (𝓝 (H₁ 0)) :=
    ((hasPowerSeriesIn_continuousAt hH₁S).tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty (Nat.cast_pos.mpr hM))).congr fun z => (hFH₁ z).symm
  have hbdd₁ : IsBoundedAtImInfty F₁ := isBoundedAtImInfty_of_tendsto hlim₁
  let G : ℂ → ℂ := cuspFunction 1 F₁
  have hGA : AnalyticAt ℂ G 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hper₁ hhol₁ hbdd₁
  obtain ⟨g, rg, hrg, hg⟩ := hasPowerSeriesIn_of_analyticAt hGA
  obtain ⟨h, rh, hrh, hhS, hh⟩ := hH₁S
  have hGuM : ∀ u : ℂ, ‖u‖ < min (min (rg / 2) (rh / 2)) (1 / 2) → G (u ^ M) = H₁ u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [zero_pow hM.ne']
      rw [show G 0 = cuspFunction 1 F₁ 0 from rfl,
        UpperHalfPlane.cuspFunction_apply_zero zero_lt_one hGA hper₁]
      exact hlim₁.limUnder_eq
    · have hu_lt1 : ‖u‖ < 1 := by have := lt_of_lt_of_le hu (min_le_right _ _); linarith
      let z : ℍ := ⟨Function.Periodic.invQParam M u,
        Function.Periodic.im_invQParam_pos_of_norm_lt_one (Nat.cast_pos.mpr hM) hu_lt1 hu0⟩
      have hqz : qParam M z = u := Function.Periodic.qParam_right_inv hM_ne hu0
      have hq1z : qParam 1 z = u ^ M := by rw [← hqM_pow z, hqz]
      calc G (u ^ M) = cuspFunction 1 F₁ (qParam 1 z) := by rw [hq1z]
        _ = F₁ z := UpperHalfPlane.eq_cuspFunction z one_ne_zero hper₁
        _ = H₁ (qParam M z) := hFH₁ z
        _ = H₁ u := by rw [hqz]
  let r₀ := min (min (rg / 2) (rh / 2)) (1 / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min (half_pos hrg) (half_pos hrh)) (by norm_num)
  have hcomp : ∀ u : ℂ, ‖u‖ < r₀ →
      HasSum (fun n : ℕ => (if M ∣ n then g (n / M) else 0) * u ^ n) (H₁ u) := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by have := lt_of_lt_of_le hu (min_le_right _ _); linarith
    have huM_lt : ‖u ^ M‖ < rg := by
      rw [norm_pow]
      have h1 : ‖u‖ ^ M ≤ ‖u‖ := by
        rcases M with _ | M'
        · omega
        · calc ‖u‖ ^ (M' + 1) = ‖u‖ * ‖u‖ ^ M' := by rw [pow_succ']
            _ ≤ ‖u‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu1) (norm_nonneg _)
            _ = ‖u‖ := mul_one _
      have h2 : ‖u‖ < rg / 2 := lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hbase := hg (u ^ M) huM_lt
    rw [hGuM u hu] at hbase
    have hinj : Function.Injective (fun m : ℕ => M * m) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hM h
    rw [← hinj.hasSum_iff (f := fun n : ℕ => (if M ∣ n then g (n / M) else 0) * u ^ n)]
    · refine hbase.congr_fun fun m => ?_
      change (if M ∣ M * m then g (M * m / M) else 0) * u ^ (M * m) = g m * (u ^ M) ^ m
      have hdiv : M ∣ M * m := ⟨m, rfl⟩
      rw [if_pos hdiv, Nat.mul_div_right _ hM, pow_mul]
    · intro n hn
      have hndiv : ¬ M ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
      simp [hndiv]
  have hg_eq : ∀ m : ℕ, g m = h (M * m) := by
    intro m
    have hEq := powerSeries_coeff_eq (lt_min hr₀ hrh) fun u hu =>
      ⟨H₁ u, hcomp u (lt_of_lt_of_le hu (min_le_left _ _)),
        hh u (lt_of_lt_of_le hu (min_le_right _ _))⟩
    have hm := hEq (M * m)
    have hdiv : M ∣ M * m := ⟨m, rfl⟩
    simpa [hdiv, Nat.mul_div_right _ hM] using hm
  have hGS : HasPowerSeriesIn S G :=
    ⟨g, rg, hrg, fun m => by rw [hg_eq m]; exact hhS (M * m), hg⟩
  refine exists_poly_in_j_of_period_one K F G hinv hhol hGS fun z => ?_
  exact (UpperHalfPlane.eq_cuspFunction z one_ne_zero hper₁).symm

/-! ### Section 3: Modular polynomial integrality
(`IsIntegral ℤ (jInv z) → IsIntegral ℤ (jInv (γ • z))`) -/

def upperTriReps (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 M ×ˢ (Finset.range M ×ˢ Finset.Icc 1 M)).filter
    (fun t => t.1 * t.2.2 = M ∧ t.2.1 < t.2.2)

def upperMat (t : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(t.1 : ℤ), (t.2.1 : ℤ); 0, (t.2.2 : ℤ)]

lemma upperMat_det (t : ℕ × ℕ × ℕ) : (upperMat t).det = (t.1 : ℤ) * (t.2.2 : ℤ) := by
  simp [upperMat, Matrix.det_fin_two]

lemma mem_upperTriReps {M : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ upperTriReps M ↔ 0 < t.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.2 = M ∧ t.2.1 < t.2.2 := by
  simp only [upperTriReps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨_, h2, _⟩⟩, hmul, hlt⟩
    exact ⟨by omega, by omega, hmul, hlt⟩
  · rintro ⟨ha, hd, hmul, hlt⟩
    refine ⟨⟨⟨by omega, ?_⟩, ⟨?_, by omega, ?_⟩⟩, hmul, hlt⟩
    · nlinarith
    · have : t.2.2 ≤ M := by nlinarith
      omega
    · nlinarith

noncomputable def upperAct (t : ℕ × ℕ × ℕ) (ht : 0 < t.1 ∧ 0 < t.2.2) (z : ℍ) : ℍ :=
  ⟨((t.1 : ℂ) * (z : ℂ) + (t.2.1 : ℂ)) / (t.2.2 : ℂ), by
    have ha : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr ht.1
    have hd : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr ht.2
    have hdiv : (((t.1 : ℂ) * (z : ℂ) + (t.2.1 : ℂ)) / (t.2.2 : ℂ)).im =
        (t.1 : ℝ) * z.im / (t.2.2 : ℝ) := by
      rw [show (t.2.2 : ℂ) = ((t.2.2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp [Complex.mul_im]
    rw [hdiv]; exact div_pos (mul_pos ha z.im_pos) hd⟩

noncomputable def intMatToGLReal (B : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < B.det) :
    GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (B.map (Int.castRingHom ℝ)) (by
    have h1 : (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) := by
      simp [Matrix.det_fin_two]
    rw [h1]; exact_mod_cast hdet.ne')

lemma intMatToGLReal_det_pos (B : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < B.det) :
    0 < (intMatToGLReal B hdet).det.val := by
  change 0 < (B.map (Int.castRingHom ℝ)).det
  have h1 : (B.map (Int.castRingHom ℝ)).det = (B.det : ℝ) := by
    simp [Matrix.det_fin_two]
  rw [h1]; exact_mod_cast hdet

lemma intMatToGLReal_mul (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₁ : 0 < B₁.det) (h₂ : 0 < B₂.det) :
    intMatToGLReal (B₁ * B₂) (by rw [Matrix.det_mul]; exact mul_pos h₁ h₂) =
      intMatToGLReal B₁ h₁ * intMatToGLReal B₂ h₂ := by
  ext i j
  change ((B₁ * B₂).map (Int.castRingHom ℝ)) i j =
    (B₁.map (Int.castRingHom ℝ) * B₂.map (Int.castRingHom ℝ)) i j
  rw [← RingHom.mapMatrix_apply, map_mul]; rfl

lemma intMatToGLReal_sl (U : SL(2, ℤ)) :
    intMatToGLReal U.1 (by rw [U.2]; exact zero_lt_one) = (U : GL (Fin 2) ℝ) := by
  ext i j
  simp [intMatToGLReal]

lemma upperAct_eq_intMatToGLReal {M : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ upperTriReps M) (z : ℍ) :
    upperAct t ⟨(mem_upperTriReps.mp ht).1, (mem_upperTriReps.mp ht).2.1⟩ z =
      intMatToGLReal (upperMat t) (by
        rw [upperMat_det]
        exact mul_pos (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).1)
          (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).2.1)) • z := by
  have ht' := mem_upperTriReps.mp ht
  have hdet : 0 < (upperMat t).det := by
    rw [upperMat_det]; exact mul_pos (Nat.cast_pos.mpr ht'.1) (Nat.cast_pos.mpr ht'.2.1)
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (intMatToGLReal_det_pos _ hdet)]
  simp [upperAct, upperMat, intMatToGLReal, UpperHalfPlane.num, UpperHalfPlane.denom]

lemma exists_unique_upperTriRep {M : ℕ} (hM : 0 < M) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hB : B.det = (M : ℤ)) :
    ∃! t : ℕ × ℕ × ℕ, t ∈ upperTriReps M ∧ ∃ U : SL(2, ℤ), B = U.1 * upperMat t := by
  have hex : ∃ t ∈ upperTriReps M, ∃ U : SL(2, ℤ), B = U.1 * upperMat t := by
    set g : ℕ := Int.gcd (B 0 0) (B 1 0)
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have h00 : B 0 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
      have h10 : B 1 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
      rw [Matrix.det_fin_two, h00, h10] at hB; simp at hB; omega
    obtain ⟨p, hp⟩ := Int.gcd_dvd_left (a := B 0 0) (b := B 1 0)
    obtain ⟨q, hq⟩ := Int.gcd_dvd_right (a := B 0 0) (b := B 1 0)
    set u : ℤ := Int.gcdA (B 0 0) (B 1 0)
    set v : ℤ := Int.gcdB (B 0 0) (B 1 0)
    have hbez : (g : ℤ) = B 0 0 * u + B 1 0 * v := Int.gcd_eq_gcd_ab (B 0 0) (B 1 0)
    have hupvq : u * p + v * q = 1 := by
      have h1 : (g : ℤ) * (u * p + v * q) = (g : ℤ) * 1 := by
        calc (g : ℤ) * (u * p + v * q) = ((g : ℤ) * p) * u + ((g : ℤ) * q) * v := by ring
          _ = B 0 0 * u + B 1 0 * v := by rw [← hp, ← hq]
          _ = (g : ℤ) * 1 := by rw [← hbez, mul_one]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') h1
    let V : SL(2, ℤ) := ⟨!![u, v; -q, p], by simp [Matrix.det_fin_two]; linear_combination hupvq⟩
    have hVB00 : (V.1 * B) 0 0 = (g : ℤ) := by
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hbez
    have hVB10 : (V.1 * B) 1 0 = 0 := by
      have h1 : (V.1 * B) 1 0 = -q * B 0 0 + p * B 1 0 := by
        simp [V, Matrix.mul_apply, Fin.sum_univ_two]
      have hp' : B 0 0 = (g : ℤ) * p := hp
      have hq' : B 1 0 = (g : ℤ) * q := hq
      rw [h1, hp', hq']; ring
    have hVBdet : (V.1 * B).det = (M : ℤ) := by rw [Matrix.det_mul, V.2, one_mul, hB]
    have hgd : (g : ℤ) * (V.1 * B) 1 1 = (M : ℤ) := by
      rw [Matrix.det_fin_two, hVB00, hVB10] at hVBdet; linarith
    have hd_pos_int : 0 < (V.1 * B) 1 1 := by
      have hM_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
      have hg_pos' : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg_pos
      nlinarith
    set d : ℕ := ((V.1 * B) 1 1).toNat
    have hd_eq : (d : ℤ) = (V.1 * B) 1 1 := Int.toNat_of_nonneg hd_pos_int.le
    have hd_pos : 0 < d := by omega
    have hmul : g * d = M := by
      have : ((g * d : ℕ) : ℤ) = (M : ℤ) := by push_cast; rw [hd_eq]; exact hgd
      exact_mod_cast this
    set b_int : ℤ := (V.1 * B) 0 1 % (d : ℤ)
    set k : ℤ := (V.1 * B) 0 1 / (d : ℤ)
    have hb_nonneg : 0 ≤ b_int := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hb_lt_int : b_int < (d : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hd_pos)
    set b : ℕ := b_int.toNat
    have hb_eq : (b : ℤ) = b_int := Int.toNat_of_nonneg hb_nonneg
    have hb_lt : b < d := by omega
    let W : SL(2, ℤ) := ⟨!![1, -k; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hWVB : W.1 * (V.1 * B) = upperMat (g, b, d) := by
      ext i j
      fin_cases i <;> fin_cases j
      · change (W.1 * (V.1 * B)) 0 0 = upperMat (g, b, d) 0 0
        have h0 : (W.1 * (V.1 * B)) 0 0 = (V.1 * B) 0 0 - k * (V.1 * B) 1 0 := by
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [h0, hVB00, hVB10]; simp [upperMat]
      · change (W.1 * (V.1 * B)) 0 1 = upperMat (g, b, d) 0 1
        have h0 : (W.1 * (V.1 * B)) 0 1 = (V.1 * B) 0 1 - k * (V.1 * B) 1 1 := by
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [h0, ← hd_eq]
        simp only [upperMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, hb_eq, b_int, k]
        have := Int.mul_ediv_add_emod ((V.1 * B) 0 1) (d : ℤ)
        linarith
      · change (W.1 * (V.1 * B)) 1 0 = upperMat (g, b, d) 1 0
        have h0 : (W.1 * (V.1 * B)) 1 0 = (V.1 * B) 1 0 := by
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h0, hVB10]; simp [upperMat]
      · change (W.1 * (V.1 * B)) 1 1 = upperMat (g, b, d) 1 1
        have h0 : (W.1 * (V.1 * B)) 1 1 = (V.1 * B) 1 1 := by
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h0, ← hd_eq]; simp [upperMat]
    refine ⟨(g, b, d), mem_upperTriReps.mpr ⟨hg_pos, hd_pos, hmul, hb_lt⟩, (W * V)⁻¹, ?_⟩
    have h1 : (W * V).1 * B = upperMat (g, b, d) := by
      change (W.1 * V.1) * B = _; rw [Matrix.mul_assoc, hWVB]
    calc B = ((W * V)⁻¹ * (W * V)).1 * B := by simp
      _ = (W * V)⁻¹.1 * ((W * V).1 * B) := by
          change ((W * V)⁻¹.1 * (W * V).1) * B = _; rw [Matrix.mul_assoc]
      _ = (W * V)⁻¹.1 * upperMat (g, b, d) := by rw [h1]
  obtain ⟨t₀, ht₀, U₀, hU₀⟩ := hex
  refine ⟨t₀, ⟨ht₀, U₀, hU₀⟩, ?_⟩
  rintro t₁ ⟨ht₁, U₁, hU₁⟩
  have ht₀' := mem_upperTriReps.mp ht₀
  have ht₁' := mem_upperTriReps.mp ht₁
  set W : SL(2, ℤ) := U₀⁻¹ * U₁
  have hW : W.1 * upperMat t₁ = upperMat t₀ := by
    change (U₀⁻¹.1 * U₁.1) * upperMat t₁ = upperMat t₀
    rw [Matrix.mul_assoc, ← hU₁, hU₀, ← Matrix.mul_assoc,
      show U₀⁻¹.1 * U₀.1 = (U₀⁻¹ * U₀).1 from rfl, inv_mul_cancel]
    simp
  have h10 : W.1 1 0 * (t₁.1 : ℤ) = 0 := by
    have := congr_fun (congr_fun hW 1) 0
    simpa [upperMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hW10 : W.1 1 0 = 0 :=
    (mul_eq_zero.mp h10).resolve_right (Nat.cast_ne_zero.mpr ht₁'.1.ne')
  have hWdet : W.1 0 0 * W.1 1 1 = 1 := by
    have := W.2; rw [Matrix.det_fin_two, hW10] at this; linarith
  have h00 : W.1 0 0 * (t₁.1 : ℤ) = (t₀.1 : ℤ) := by
    have := congr_fun (congr_fun hW 0) 0
    simpa [upperMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hW00_pos : 0 < W.1 0 0 := by
    have : (0 : ℤ) < (t₀.1 : ℤ) := Nat.cast_pos.mpr ht₀'.1
    have : (0 : ℤ) < (t₁.1 : ℤ) := Nat.cast_pos.mpr ht₁'.1
    nlinarith
  have hW00 : W.1 0 0 = 1 := by
    have := Int.eq_one_or_neg_one_of_mul_eq_one hWdet; omega
  have hW11 : W.1 1 1 = 1 := by rw [hW00, one_mul] at hWdet; exact hWdet
  have ha_eq : t₁.1 = t₀.1 := by rw [hW00, one_mul] at h00; exact_mod_cast h00
  have hd_eq : t₁.2.2 = t₀.2.2 := by
    have := congr_fun (congr_fun hW 1) 1
    simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two, hW10, hW11] at this
    exact_mod_cast this
  have h01 : (t₁.2.1 : ℤ) + W.1 0 1 * (t₁.2.2 : ℤ) = (t₀.2.1 : ℤ) := by
    have := congr_fun (congr_fun hW 0) 1
    simpa [upperMat, Matrix.mul_apply, Fin.sum_univ_two, hW00] using this
  have hb_eq : t₁.2.1 = t₀.2.1 := by
    have hlt0 : (t₀.2.1 : ℤ) < (t₁.2.2 : ℤ) := by rw [hd_eq]; exact_mod_cast ht₀'.2.2.2
    have hlt1 : (t₁.2.1 : ℤ) < (t₁.2.2 : ℤ) := by exact_mod_cast ht₁'.2.2.2
    have hW01 : W.1 0 1 = 0 := by nlinarith
    rw [hW01, zero_mul, add_zero] at h01; exact_mod_cast h01
  rcases t₀ with ⟨a₀, b₀, d₀⟩
  rcases t₁ with ⟨a₁, b₁, d₁⟩
  simp only at ha_eq hb_eq hd_eq
  subst ha_eq; subst hb_eq; subst hd_eq; rfl

lemma hasPowerSeriesIn_coeff_prod_linear {ι : Type*} {S : Subring ℂ} (s : Finset ι)
    {A B : ι → ℂ → ℂ}
    (hA : ∀ i ∈ s, HasPowerSeriesIn S (A i))
    (hB : ∀ i ∈ s, HasPowerSeriesIn S (B i)) :
    ∀ k : ℕ, HasPowerSeriesIn S
      (fun u : ℂ => (∏ i ∈ s, (Polynomial.C (A i u) * Polynomial.X -
        Polynomial.C (B i u))).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    have : (fun _ : ℂ => (1 : Polynomial ℂ).coeff k) =
        fun _ => if k = 0 then (1 : ℂ) else 0 := by ext _; rw [Polynomial.coeff_one]
    simp only [Finset.prod_empty, this]
    split_ifs
    · exact hasPowerSeriesIn_const S.one_mem
    · exact hasPowerSeriesIn_const S.zero_mem
  | insert a s ha ih =>
    intro k
    have hAa := hA a (Finset.mem_insert_self a s)
    have hBa := hB a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have hcoeff : ∀ u : ℂ,
        (∏ i ∈ insert a s, (Polynomial.C (A i u) * Polynomial.X - Polynomial.C (B i u))).coeff k =
          (if k = 0 then 0 else A a u * (∏ i ∈ s, (Polynomial.C (A i u) * Polynomial.X -
            Polynomial.C (B i u))).coeff (k - 1)) -
          B a u * (∏ i ∈ s, (Polynomial.C (A i u) * Polynomial.X -
            Polynomial.C (B i u))).coeff k := by
      intro u
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [funext hcoeff]
    refine hasPowerSeriesIn_sub ?_ (hasPowerSeriesIn_mul hBa (ih' k))
    split_ifs
    · exact hasPowerSeriesIn_const S.zero_mem
    · exact hasPowerSeriesIn_mul hAa (ih' (k - 1))

lemma mdifferentiable_coeff_prod_linear {ι : Type*} (s : Finset ι)
    {A B : ι → ℍ → ℂ} (hA : ∀ i ∈ s, MDiff (A i)) (hB : ∀ i ∈ s, MDiff (B i)) :
    ∀ k : ℕ, MDiff (fun z : ℍ => ((∏ i ∈ s, (Polynomial.C (A i z) * Polynomial.X -
      Polynomial.C (B i z))).coeff k : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    have : (fun _ : ℍ => ((1 : Polynomial ℂ).coeff k : ℂ)) =
        fun _ => (if k = 0 then (1 : ℂ) else 0) := by ext _; rw [Polynomial.coeff_one]
    simp only [Finset.prod_empty, this]
    exact mdifferentiable_const
  | insert a s ha ih =>
    intro k
    have hAa := hA a (Finset.mem_insert_self a s)
    have hBa := hB a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have hcoeff : ∀ z : ℍ,
        (∏ i ∈ insert a s, (Polynomial.C (A i z) * Polynomial.X - Polynomial.C (B i z))).coeff k =
          (if k = 0 then 0 else A a z * (∏ i ∈ s, (Polynomial.C (A i z) * Polynomial.X -
            Polynomial.C (B i z))).coeff (k - 1)) -
          B a z * (∏ i ∈ s, (Polynomial.C (A i z) * Polynomial.X -
            Polynomial.C (B i z))).coeff k := by
      intro z
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [funext hcoeff, UpperHalfPlane.mdifferentiable_iff]
    have h2 := (UpperHalfPlane.mdifferentiable_iff.mp hBa).mul
      (UpperHalfPlane.mdifferentiable_iff.mp (ih' k))
    refine DifferentiableOn.sub ?_ h2
    split_ifs
    · exact differentiableOn_const 0
    · exact (UpperHalfPlane.mdifferentiable_iff.mp hAa).mul
        (UpperHalfPlane.mdifferentiable_iff.mp (ih' (k - 1)))

noncomputable def upperAct' (t : ℕ × ℕ × ℕ) (w : ℍ) : ℍ :=
  if h : 0 < t.1 ∧ 0 < t.2.2 then upperAct t h w else w

lemma upperAct'_eq {M : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ upperTriReps M) (w : ℍ) :
    upperAct' t w = upperAct t ⟨(mem_upperTriReps.mp ht).1, (mem_upperTriReps.mp ht).2.1⟩ w := by
  simp [upperAct', (mem_upperTriReps.mp ht).1, (mem_upperTriReps.mp ht).2.1]

noncomputable def modularPoly (M : ℕ) (w : ℍ) : Polynomial ℂ :=
  ∏ t ∈ upperTriReps M, (Polynomial.X - Polynomial.C (jInv (upperAct' t w)))

noncomputable def permUpperRep {M : ℕ} (hM_pos : 0 < M) (S : SL(2, ℤ))
    (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if ht : t ∈ upperTriReps M then
    (exists_unique_upperTriRep hM_pos (upperMat t * S.1) (by
      rw [Matrix.det_mul, S.2, mul_one, upperMat_det]
      exact_mod_cast (mem_upperTriReps.mp ht).2.2.1)).choose
  else t

lemma permUpperRep_spec {M : ℕ} (hM_pos : 0 < M) (S : SL(2, ℤ))
    {t : ℕ × ℕ × ℕ} (ht : t ∈ upperTriReps M) :
    permUpperRep hM_pos S t ∈ upperTriReps M ∧
      ∃ U : SL(2, ℤ), upperMat t * S.1 = U.1 * upperMat (permUpperRep hM_pos S t) := by
  simp only [permUpperRep, ht, ↓reduceDIte]
  exact (exists_unique_upperTriRep hM_pos (upperMat t * S.1) (by
    rw [Matrix.det_mul, S.2, mul_one, upperMat_det]
    exact_mod_cast (mem_upperTriReps.mp ht).2.2.1)).choose_spec.1

lemma permUpperRep_injOn {M : ℕ} (hM_pos : 0 < M) (S : SL(2, ℤ)) :
    Set.InjOn (permUpperRep hM_pos S) (upperTriReps M) := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨_, U₁, hU₁⟩ := permUpperRep_spec hM_pos S ht₁
  obtain ⟨_, U₂, hU₂⟩ := permUpperRep_spec hM_pos S ht₂
  rw [heq] at hU₁
  have h1 : upperMat t₁ = (U₁ * U₂⁻¹).1 * upperMat t₂ := by
    have hSinv : (upperMat t₁ * S.1) * S⁻¹.1 = upperMat t₁ := by
      rw [Matrix.mul_assoc]; change upperMat t₁ * (S * S⁻¹).1 = _; simp
    have hU2 : U₂⁻¹.1 * (U₂.1 * upperMat (permUpperRep hM_pos S t₂)) =
        upperMat (permUpperRep hM_pos S t₂) := by
      rw [← Matrix.mul_assoc]; change (U₂⁻¹ * U₂).1 * _ = _; simp
    calc upperMat t₁ = (upperMat t₁ * S.1) * S⁻¹.1 := hSinv.symm
      _ = (U₁.1 * upperMat (permUpperRep hM_pos S t₂)) * S⁻¹.1 := by rw [hU₁]
      _ = U₁.1 * ((U₂⁻¹.1 * (U₂.1 * upperMat (permUpperRep hM_pos S t₂))) * S⁻¹.1) := by
          rw [hU2, Matrix.mul_assoc]
      _ = U₁.1 * ((U₂⁻¹.1 * (upperMat t₂ * S.1)) * S⁻¹.1) := by rw [← hU₂]
      _ = (U₁.1 * U₂⁻¹.1) * (upperMat t₂ * (S * S⁻¹).1) := by
          change _ = (U₁.1 * U₂⁻¹.1) * (upperMat t₂ * (S.1 * S⁻¹.1))
          simp only [Matrix.mul_assoc]
      _ = (U₁ * U₂⁻¹).1 * upperMat t₂ := by simp
  have hdet1 : (upperMat t₁).det = (M : ℤ) := by
    rw [upperMat_det]; exact_mod_cast (mem_upperTriReps.mp ht₁).2.2.1
  exact (exists_unique_upperTriRep hM_pos (upperMat t₁) hdet1).unique
    ⟨ht₁, 1, by simp⟩ ⟨ht₂, U₁ * U₂⁻¹, h1⟩

lemma jInv_upperAct'_sl {M : ℕ} (hM_pos : 0 < M) (S : SL(2, ℤ))
    {t : ℕ × ℕ × ℕ} (ht : t ∈ upperTriReps M) (w : ℍ) :
    jInv (upperAct' t (S • w)) = jInv (upperAct' (permUpperRep hM_pos S t) w) := by
  obtain ⟨hft, U, hU⟩ := permUpperRep_spec hM_pos S ht
  rw [upperAct'_eq ht (S • w), upperAct'_eq hft w,
    upperAct_eq_intMatToGLReal ht (S • w), upperAct_eq_intMatToGLReal hft w]
  have hdet_t : 0 < (upperMat t).det := by
    rw [upperMat_det]
    exact mul_pos (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).1)
      (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).2.1)
  have hdet_ft : 0 < (upperMat (permUpperRep hM_pos S t)).det := by
    rw [upperMat_det]
    exact mul_pos (Nat.cast_pos.mpr (mem_upperTriReps.mp hft).1)
      (Nat.cast_pos.mpr (mem_upperTriReps.mp hft).2.1)
  have hgl : intMatToGLReal (upperMat t) hdet_t * (S : GL (Fin 2) ℝ) =
      (U : GL (Fin 2) ℝ) * intMatToGLReal (upperMat (permUpperRep hM_pos S t)) hdet_ft := by
    rw [← intMatToGLReal_sl S, ← intMatToGLReal_sl U, ← intMatToGLReal_mul, ← intMatToGLReal_mul]
    congr 1
  rw [ModularGroup.sl_moeb, ← mul_smul, hgl, mul_smul, ← ModularGroup.sl_moeb]
  exact jInv_sl2z_invariant U _

lemma modularPoly_sl2z_invariant {M : ℕ} (hM_pos : 0 < M) (S : SL(2, ℤ)) (w : ℍ) :
    modularPoly M (S • w) = modularPoly M w := by
  have hmem : ∀ t ∈ upperTriReps M, permUpperRep hM_pos S t ∈ upperTriReps M :=
    fun t ht => (permUpperRep_spec hM_pos S ht).1
  have hinj := permUpperRep_injOn hM_pos S
  have hsurj : ∀ y ∈ upperTriReps M,
      ∃ x, ∃ (_ : x ∈ upperTriReps M), permUpperRep hM_pos S x = y := by
    have heq_set : Finset.image (permUpperRep hM_pos S) (upperTriReps M) = upperTriReps M :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem)
        (le_of_eq (Finset.card_image_of_injOn hinj).symm)
    intro y hy
    rw [← heq_set] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  refine Finset.prod_bij (fun t _ => permUpperRep hM_pos S t) hmem
    (fun t₁ ht₁ t₂ ht₂ h => hinj ht₁ ht₂ h) hsurj fun t ht => ?_
  rw [jInv_upperAct'_sl hM_pos S ht w]

lemma modularPoly_coeff_poly {M : ℕ} (hM_pos : 0 < M) (k : ℕ) :
    ∃ P : Polynomial ℂ, (∀ m, P.coeff m ∈ (integralClosure ℤ ℂ).toSubring) ∧
      ∀ w : ℍ, (modularPoly M w).coeff k = P.eval (jInv w) := by
  let O : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζ_pow : ζ ^ M = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hMc]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_mem : ζ ∈ O := by
    refine ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM_pos.ne', ?_⟩
    simp [hζ_pow]
  have hζ_inv_mem : ζ⁻¹ ∈ O := by
    have hinv : ζ⁻¹ = ζ ^ (M - 1) :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hM_pos, hζ_pow])
    rw [hinv]; exact O.pow_mem hζ_mem _
  let Ht (t : ℕ × ℕ × ℕ) (u : ℂ) : ℂ :=
    (ζ⁻¹) ^ (t.1 * t.2.1) * gJ (ζ ^ (t.1 * t.2.1) * u ^ (t.1 ^ 2))
  have hHt_eq : ∀ t ∈ upperTriReps M, ∀ w : ℍ,
      (qParam M w) ^ (t.1 ^ 2) * jInv (upperAct' t w) = Ht t (qParam M w) := by
    intro t ht w
    have ht' := mem_upperTriReps.mp ht
    rw [upperAct'_eq ht w]
    have hq_act : qParam 1 (upperAct t ⟨ht'.1, ht'.2.1⟩ w) =
        ζ ^ (t.1 * t.2.1) * (qParam M w) ^ (t.1 ^ 2) := by
      simp only [qParam, upperAct, UpperHalfPlane.coe_mk, ζ, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1
      have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hdc : (t.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht'.2.1.ne'
      have hmulc : (t.1 : ℂ) * (t.2.2 : ℂ) = (M : ℂ) := by exact_mod_cast ht'.2.2.1
      push_cast; field_simp [hMc, hdc]; rw [← hmulc]; ring
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have h1 := qParam_mul_jInv_eq_gJ (upperAct t ⟨ht'.1, ht'.2.1⟩ w)
    rw [hq_act] at h1
    simp only [Ht]; rw [← h1]
    have hinv : (ζ⁻¹) ^ (t.1 * t.2.1) * ζ ^ (t.1 * t.2.1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
    calc (qParam M w) ^ (t.1 ^ 2) * jInv (upperAct t ⟨ht'.1, ht'.2.1⟩ w)
        = ((ζ⁻¹) ^ (t.1 * t.2.1) * ζ ^ (t.1 * t.2.1)) *
            ((qParam M w) ^ (t.1 ^ 2) * jInv (upperAct t ⟨ht'.1, ht'.2.1⟩ w)) := by
              rw [hinv, one_mul]
      _ = (ζ⁻¹) ^ (t.1 * t.2.1) *
            (ζ ^ (t.1 * t.2.1) * (qParam M w) ^ (t.1 ^ 2) *
              jInv (upperAct t ⟨ht'.1, ht'.2.1⟩ w)) := by ring
  have hHt_in : ∀ t ∈ upperTriReps M, HasPowerSeriesIn O (Ht t) := by
    intro t ht
    have ht' := mem_upperTriReps.mp ht
    exact hasPowerSeriesIn_const_mul (O.pow_mem hζ_inv_mem _)
      (hasPowerSeriesIn_comp_smul_pow (hasPowerSeriesIn_mono bot_le hasPowerSeriesIn_gJ)
        (O.pow_mem hζ_mem _) (pow_pos ht'.1 2))
  let K : ℕ := ∑ t ∈ upperTriReps M, t.1 ^ 2
  refine exists_poly_in_j_of_sl2z_laurent (S := O) (M := M) (K := K) hM_pos
    (H := fun u : ℂ => (∏ t ∈ upperTriReps M,
      (Polynomial.C (u ^ (t.1 ^ 2)) * Polynomial.X - Polynomial.C (Ht t u))).coeff k)
    (fun S w => by rw [modularPoly_sl2z_invariant hM_pos S w]) ?_ ?_ ?_
  · have h1 := mdifferentiable_coeff_prod_linear (upperTriReps M)
      (A := fun _ _ => (1 : ℂ)) (B := fun t w => jInv (upperAct' t w))
      (fun _ _ => mdifferentiable_const) (fun t ht => ?_) k
    · have hfun : (fun w : ℍ => (modularPoly M w).coeff k) =
          fun z : ℍ => (∏ i ∈ upperTriReps M,
            (Polynomial.C (1 : ℂ) * Polynomial.X - Polynomial.C (jInv (upperAct' i z)))).coeff k :=
              by
        ext w; simp [modularPoly]
      rw [hfun]; exact h1
    · have hact_eq' : (fun w : ℍ => jInv (upperAct' t w)) =
          fun w : ℍ => jInv (intMatToGLReal (upperMat t) (by
            rw [upperMat_det]
            exact mul_pos (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).1)
              (Nat.cast_pos.mpr (mem_upperTriReps.mp ht).2.1)) • w) := by
        ext w; rw [upperAct'_eq ht w, upperAct_eq_intMatToGLReal ht w]
      rw [hact_eq']
      exact jInv_mdiff.comp (UpperHalfPlane.mdifferentiable_smul (intMatToGLReal_det_pos _ _))
  · exact hasPowerSeriesIn_coeff_prod_linear (upperTriReps M)
      (A := fun t u => u ^ (t.1 ^ 2)) (B := Ht)
      (fun t _ => hasPowerSeriesIn_pow hasPowerSeriesIn_id (t.1 ^ 2)) hHt_in k
  · intro w
    have hprod_eq : Polynomial.C ((qParam M w) ^ K) * modularPoly M w =
        ∏ t ∈ upperTriReps M,
          (Polynomial.C ((qParam M w) ^ (t.1 ^ 2)) * Polynomial.X -
            Polynomial.C (Ht t (qParam M w))) := by
      simp only [modularPoly, K]
      rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [mul_sub, ← map_mul, hHt_eq t ht w]
    have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff k) hprod_eq
    rw [Polynomial.coeff_C_mul] at hcoeff
    exact hcoeff

lemma isIntegral_jInv_gl2QPosAct {γ : GL2QPos} {z : ℍ} (hz : IsIntegral ℤ (jInv z)) :
    IsIntegral ℤ (jInv (gl2QPosAct γ z)) := by
  let d₀ : ℕ := (γ.1.1 0 0).den * (γ.1.1 0 1).den * (γ.1.1 1 0).den * (γ.1.1 1 1).den
  have hd₀_pos : 0 < d₀ := by
    have := (γ.1.1 0 0).pos; have := (γ.1.1 0 1).pos
    have := (γ.1.1 1 0).pos; have := (γ.1.1 1 1).pos
    positivity
  have hmul_int : ∀ i j : Fin 2, ∃ n : ℤ, ((d₀ : ℚ) * γ.1.1 i j) = (n : ℚ) := by
    intro i j
    have hdvd : (γ.1.1 i j).den ∣ d₀ := by
      fin_cases i <;> fin_cases j <;> simp only [d₀]
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℤ) * (γ.1.1 i j).num, ?_⟩
    rw [hm]
    have hden_ne : ((γ.1.1 i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (γ.1.1 i j).pos.ne'
    have hrat := (Rat.num_div_den (γ.1.1 i j)).symm
    push_cast
    calc ((γ.1.1 i j).den : ℚ) * (m : ℚ) * γ.1.1 i j
        = ((γ.1.1 i j).den : ℚ) * (m : ℚ) * ((γ.1.1 i j).num / (γ.1.1 i j).den) := by rw [← hrat]
      _ = (m : ℚ) * (γ.1.1 i j).num := by field_simp [hden_ne]
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (hmul_int i j).choose
  have hA_rat : ∀ i j : Fin 2, (A i j : ℚ) = (d₀ : ℚ) * γ.1.1 i j :=
    fun i j => (hmul_int i j).choose_spec.symm
  have hA_det_rat : (A.det : ℚ) = (d₀ : ℚ) ^ 2 * γ.1.det.val := by
    simp only [Matrix.det_fin_two, Matrix.GeneralLinearGroup.val_det_apply]
    push_cast; rw [hA_rat 0 0, hA_rat 1 1, hA_rat 0 1, hA_rat 1 0]; ring
  have hA_det_pos : 0 < A.det := by
    have : (0 : ℚ) < (A.det : ℚ) := by
      rw [hA_det_rat]; exact mul_pos (pow_pos (Nat.cast_pos.mpr hd₀_pos) 2) γ.2
    exact_mod_cast this
  set M : ℕ := A.det.toNat
  have hM_eq : (M : ℤ) = A.det := Int.toNat_of_nonneg hA_det_pos.le
  have hM_pos : 0 < M := by omega
  have hact_eq : gl2QPosAct γ z = intMatToGLReal A hA_det_pos • z := by
    have hdetQ : 0 < (gl2QToReal γ.1).det.val := by
      have h1 : (gl2QToReal γ.1).det.val = (γ.1.det.val : ℝ) := by
        change ((γ.1.1).map (Rat.castHom ℝ)).det = (γ.1.1.det : ℝ)
        simp [Matrix.det_fin_two]
      rw [h1]; exact_mod_cast γ.2
    ext
    rw [gl2QPosAct, UpperHalfPlane.coe_smul_of_det_pos hdetQ,
      UpperHalfPlane.coe_smul_of_det_pos (intMatToGLReal_det_pos A hA_det_pos)]
    have hA_real : ∀ i j : Fin 2,
        ((intMatToGLReal A hA_det_pos : GL (Fin 2) ℝ) i j : ℂ) =
          (d₀ : ℂ) * ((gl2QToReal γ.1 : GL (Fin 2) ℝ) i j : ℂ) := by
      intro i j
      have h1 : (A i j : ℝ) = (d₀ : ℝ) * (γ.1.1 i j : ℝ) := by exact_mod_cast hA_rat i j
      change ((A i j : ℝ) : ℂ) = (d₀ : ℂ) * ((γ.1.1 i j : ℝ) : ℂ)
      rw [h1]; push_cast; rfl
    have hd₀_c : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
    have hnum : UpperHalfPlane.num (intMatToGLReal A hA_det_pos) z =
        (d₀ : ℂ) * UpperHalfPlane.num (gl2QToReal γ.1) z := by
      simp only [UpperHalfPlane.num, hA_real]; ring
    have hden : UpperHalfPlane.denom (intMatToGLReal A hA_det_pos) z =
        (d₀ : ℂ) * UpperHalfPlane.denom (gl2QToReal γ.1) z := by
      simp only [UpperHalfPlane.denom, hA_real]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hd₀_c]
  obtain ⟨t₀, ⟨ht₀, U₀, hU₀⟩, _⟩ := exists_unique_upperTriRep hM_pos A hM_eq.symm
  have hj_eq : jInv (gl2QPosAct γ z) = jInv (upperAct' t₀ z) := by
    rw [hact_eq, upperAct'_eq ht₀ z, upperAct_eq_intMatToGLReal ht₀ z]
    have hdet_t₀ : 0 < (upperMat t₀).det := by
      rw [upperMat_det]
      exact mul_pos (Nat.cast_pos.mpr (mem_upperTriReps.mp ht₀).1)
        (Nat.cast_pos.mpr (mem_upperTriReps.mp ht₀).2.1)
    have hgl : intMatToGLReal A hA_det_pos =
        (U₀ : GL (Fin 2) ℝ) * intMatToGLReal (upperMat t₀) hdet_t₀ := by
      rw [← intMatToGLReal_sl U₀, ← intMatToGLReal_mul]; congr 1
    rw [hgl, mul_smul]
    exact jInv_sl2z_invariant U₀ _
  let OA : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  have hFM_monic : (modularPoly M z).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
  have hFM_root : (modularPoly M z).eval (jInv (gl2QPosAct γ z)) = 0 := by
    rw [hj_eq]
    simp only [modularPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ht₀ (by simp)
  have hFM_coeffs_in_O : ∀ k : ℕ, (modularPoly M z).coeff k ∈ OA := by
    intro k
    obtain ⟨P, hPO, hPeq⟩ := modularPoly_coeff_poly hM_pos k
    rw [hPeq z, Polynomial.eval_eq_sum_range]
    exact OA.toSubring.sum_mem fun m _ => OA.toSubring.mul_mem (hPO m) (OA.toSubring.pow_mem hz m)
  let Q : Polynomial OA :=
    ∑ k ∈ Finset.range ((modularPoly M z).natDegree + 1),
      Polynomial.C ⟨(modularPoly M z).coeff k, hFM_coeffs_in_O k⟩ * Polynomial.X ^ k
  have hQ_map : Q.map (algebraMap OA ℂ) = modularPoly M z := by
    ext k
    simp only [Q, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < (modularPoly M z).natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b hb
        have hlt := Finset.mem_range.mp hb
        have : k ≠ b := by omega
        simp [this]
  have hQ_monic : Q.Monic := by
    have hinj : Function.Injective (algebraMap OA ℂ) := Subtype.val_injective
    have hdeg : Q.natDegree = (modularPoly M z).natDegree := by
      rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective hinj]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    have h1 := congr_arg (fun p : Polynomial ℂ => p.coeff (modularPoly M z).natDegree) hQ_map
    simpa [Polynomial.coeff_map] using h1.trans hFM_monic.leadingCoeff
  have hint_O : IsIntegral OA (jInv (gl2QPosAct γ z)) := by
    refine ⟨Q, hQ_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hQ_map, hFM_root]
  exact isIntegral_trans (R := ℤ) _ hint_O

/-! ### Section 4: Explicit `logEta`, `lam`, `gFunc`, `Gamma 2` generators, and noncongruence `Γ` -/

lemma convex_upperHalfPlaneSet : Convex ℝ upperHalfPlaneSet := by
  intro x hx y hy a b ha hb hab
  simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.add_im,
    Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hx hy ⊢
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; linarith
  · have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

lemma isPreconnected_upperHalfPlaneSet : IsPreconnected upperHalfPlaneSet :=
  convex_upperHalfPlaneSet.isPreconnected

lemma eventually_ne_zero_nhdsNE_of_analytic {f : ℂ → ℂ} {z₀ z₁ : ℂ}
    (hf : AnalyticOnNhd ℂ f upperHalfPlaneSet) (hz₀ : z₀ ∈ upperHalfPlaneSet)
      (hz₁ : z₁ ∈ upperHalfPlaneSet) (h1 : f z₁ ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z₀, f w ≠ 0 := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hnot' : ∃ᶠ w in 𝓝[≠] z₀, f w = 0 := hnot.mono fun _ h => not_not.mp h
  exact h1 (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_upperHalfPlaneSet hz₀ hnot' hz₁)

lemma eventually_ne_nhdsNE_of_analytic {f g : ℂ → ℂ} {z₀ z₁ : ℂ}
    (hf : AnalyticOnNhd ℂ f upperHalfPlaneSet) (hg : AnalyticOnNhd ℂ g upperHalfPlaneSet)
    (hz₀ : z₀ ∈ upperHalfPlaneSet) (hz₁ : z₁ ∈ upperHalfPlaneSet) (h1 : f z₁ ≠ g z₁) :
    ∀ᶠ w in 𝓝[≠] z₀, f w ≠ g w := by
  have h := eventually_ne_zero_nhdsNE_of_analytic (hf.sub hg) hz₀ hz₁ (sub_ne_zero.mpr h1)
  exact h.mono fun _ hw heq => hw (sub_eq_zero.mpr heq)

lemma nhdsNE_neBot_complex (z : ℂ) : (𝓝[≠] z).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot => ?_
  have hmem : (∅ : Set ℂ) ∈ 𝓝[≠] z := by rw [hbot]; exact Filter.mem_bot
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  have hpt : z + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z ε ∩ ({z}ᶜ : Set ℂ) := by
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hε]; linarith
    · simp [Set.mem_compl_iff, Set.mem_singleton_iff, hε.ne']
  exact hball hpt

lemma norm_eta_q_eq (n : ℕ) (z : ℂ) :
    ‖ModularForm.eta_q n z‖ = Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * z.im) := by
  rw [ModularForm.eta_q_eq_cexp, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_eta_q_lt_one (n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ‖ModularForm.eta_q n z‖ <
  1 := by
  rw [norm_eta_q_eq, Real.exp_lt_one_iff]
  have hz' : 0 < z.im := hz
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi : 0 < Real.pi * ((n : ℝ) + 1) := mul_pos Real.pi_pos hn
  nlinarith

lemma one_sub_eta_q_mem_slitPlane (n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    1 - ModularForm.eta_q n z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : (ModularForm.eta_q n z).re ≤ ‖ModularForm.eta_q n z‖ := Complex.re_le_norm _
  have h2 : ‖ModularForm.eta_q n z‖ < 1 := norm_eta_q_lt_one n hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith

noncomputable def logEta (z : ℂ) : ℂ :=
  2 * Real.pi * Complex.I * z / 24 + ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z)

lemma summable_log_one_sub_eta_q_halfPlane {δ : ℝ} (hδ : 0 < δ) :
    let r := Real.exp (-2 * Real.pi * δ)
    Summable (fun n : ℕ => (1 / (1 - r) + 1) * r ^ (n + 1)) ∧
    ∀ (n : ℕ) (w : ℂ), δ < w.im →
      ‖Complex.log (1 - ModularForm.eta_q n w)‖ ≤ (1 / (1 - r) + 1) * r ^ (n + 1) := by
  intro r
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have h1r : 0 < 1 - r := by linarith
  refine ⟨?_, ?_⟩
  · have hg := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt)
    exact hg.mul_left (1 / (1 - r) + 1)
  · intro n w hw
    have hnorm : ‖-ModularForm.eta_q n w‖ ≤ r ^ (n + 1) := by
      rw [norm_neg, norm_eta_q_eq, show r ^ (n + 1) =
        Real.exp (((n + 1 : ℕ) : ℝ) * (-2 * Real.pi * δ)) by
          rw [← Real.exp_nat_mul]]
      apply Real.exp_le_exp.mpr
      push_cast
      have hpi : 0 < Real.pi * ((n : ℝ) + 1) := mul_pos Real.pi_pos (by positivity)
      nlinarith [hw]
    have hrpow_le : r ^ (n + 1) ≤ r := by
      rw [pow_succ']
      calc r * r ^ n ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_lt.le) hr_pos.le
        _ = r := mul_one _
    have hlt1 : ‖-ModularForm.eta_q n w‖ < 1 := lt_of_le_of_lt (le_trans hnorm hrpow_le) hr_lt
    have hlog := Complex.norm_log_one_add_le hlt1
    have hden_ne : 1 - ‖-ModularForm.eta_q n w‖ ≠ 0 := by linarith
    rw [show (1 : ℂ) + -ModularForm.eta_q n w = 1 - ModularForm.eta_q n w by ring,
      show ‖-ModularForm.eta_q n w‖ ^ 2 * (1 - ‖-ModularForm.eta_q n w‖)⁻¹ / 2 =
        ‖-ModularForm.eta_q n w‖ ^ 2 / (2 * (1 - ‖-ModularForm.eta_q n w‖)) by
          field_simp [hden_ne]] at hlog
    have hden : 1 - r ≤ 1 - ‖-ModularForm.eta_q n w‖ := by linarith
    have hsq : ‖-ModularForm.eta_q n w‖ ^ 2 ≤ ‖-ModularForm.eta_q n w‖ := by
      nlinarith [norm_nonneg (-ModularForm.eta_q n w)]
    have hfrac : ‖-ModularForm.eta_q n w‖ ^ 2 / (2 * (1 - ‖-ModularForm.eta_q n w‖)) ≤
        (1 / (1 - r)) * ‖-ModularForm.eta_q n w‖ := by
      have hpos2 : 0 < 2 * (1 - ‖-ModularForm.eta_q n w‖) := by linarith
      rw [div_le_iff₀ hpos2]
      calc ‖-ModularForm.eta_q n w‖ ^ 2 ≤ ‖-ModularForm.eta_q n w‖ := hsq
        _ = 1 * ‖-ModularForm.eta_q n w‖ := (one_mul _).symm
        _ ≤ ((1 - r)⁻¹ * (2 * (1 - r))) * ‖-ModularForm.eta_q n w‖ := by
            have hinv : (1 - r)⁻¹ * (2 * (1 - r)) = 2 := by field_simp [h1r.ne']
            rw [hinv]; linarith [norm_nonneg (-ModularForm.eta_q n w)]
        _ ≤ ((1 - r)⁻¹ * (2 * (1 - ‖-ModularForm.eta_q n w‖))) * ‖-ModularForm.eta_q n w‖ := by
            gcongr
        _ = 1 / (1 - r) * ‖-ModularForm.eta_q n w‖ * (2 * (1 - ‖-ModularForm.eta_q n w‖)) := by
            ring
    calc ‖Complex.log (1 - ModularForm.eta_q n w)‖
        ≤ ‖-ModularForm.eta_q n w‖ ^ 2 / (2 * (1 - ‖-ModularForm.eta_q n w‖)) +
            ‖-ModularForm.eta_q n w‖ := hlog
      _ ≤ (1 / (1 - r)) * ‖-ModularForm.eta_q n w‖ + ‖-ModularForm.eta_q n w‖ := by
          gcongr
      _ = (1 / (1 - r) + 1) * ‖-ModularForm.eta_q n w‖ := by ring
      _ ≤ (1 / (1 - r) + 1) * r ^ (n + 1) := by gcongr

lemma differentiableOn_logEta : DifferentiableOn ℂ logEta upperHalfPlaneSet := by
  intro z hz
  have hδ : 0 < z.im / 2 := half_pos hz
  let U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := show z.im / 2 < z.im from half_lt_self hz
  obtain ⟨hsum_u, hle_u⟩ := summable_log_one_sub_eta_q_halfPlane hδ
  have htsum_diff : DifferentiableOn ℂ (fun w => ∑' n
    : ℕ, Complex.log (1 - ModularForm.eta_q n w)) U := by
    refine differentiableOn_tsum_of_summable_norm hsum_u (fun n => ?_) hU_open
      (fun n w hw => hle_u n w hw)
    intro w hw
    have hwH : w ∈ upperHalfPlaneSet := lt_trans hδ hw
    have hdiff_q : DifferentiableAt ℂ (fun x => 1 - ModularForm.eta_q n x) w := by
      have : (fun x => 1 - ModularForm.eta_q n x) =
          fun x => 1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * x) := by
        ext x; rw [ModularForm.eta_q_eq_cexp]
      rw [this]
      exact (differentiableAt_const _).sub
        ((differentiableAt_id.const_mul _).cexp)
    exact (hdiff_q.clog (one_sub_eta_q_mem_slitPlane n hwH)).differentiableWithinAt
  have hlin : DifferentiableOn ℂ (fun w : ℂ => 2 * Real.pi * Complex.I * w / 24) U :=
    ((differentiable_id.const_mul _).div_const _).differentiableOn
  have hlog_U : DifferentiableOn ℂ logEta U := hlin.add htsum_diff
  exact (hlog_U.differentiableAt (hU_open.mem_nhds hzU)).differentiableWithinAt

lemma cexp_logEta {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : Complex.exp (logEta z) =
  ModularForm.eta z := by
  simp only [logEta, ModularForm.eta, Complex.exp_add]
  congr 1
  obtain ⟨hsum_u, hle_u⟩ := summable_log_one_sub_eta_q_halfPlane (half_pos hz)
  have hsum : Summable (fun n : ℕ => Complex.log (1 - ModularForm.eta_q n z)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      hle_u n z (half_lt_self hz)) hsum_u).of_norm
  have hprod : HasProd (fun n : ℕ => 1 - ModularForm.eta_q n z)
      (Complex.exp (∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z))) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp hsum.hasSum
    refine h1.congr fun s => ?_
    change Complex.exp (∑ n ∈ s, Complex.log (1 - ModularForm.eta_q n z)) =
      ∏ n ∈ s, (1 - ModularForm.eta_q n z)
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun n _ => ?_
    exact Complex.exp_log (ModularForm.one_sub_eta_q_ne_zero n hz)
  exact hprod.tprod_eq.symm

lemma eta_q_add_int (n : ℕ) (z : ℂ) (m : ℤ) :
    ModularForm.eta_q n (z + (m : ℂ)) = ModularForm.eta_q n z := by
  rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (m : ℂ)) = 1 := by
    have : 2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (m : ℂ) =
        (((n : ℤ) + 1) * m : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

lemma logEta_add_int (z : ℂ) (m : ℤ) :
    logEta (z + (m : ℂ)) = logEta z + 2 * Real.pi * Complex.I * (m : ℂ) / 24 := by
  simp only [logEta, eta_q_add_int]
  ring

lemma eta_add_int {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (m : ℤ) :
    ModularForm.eta (z + (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 24) * ModularForm.eta z := by
  have hz' : z + (m : ℂ) ∈ upperHalfPlaneSet := by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
  rw [← cexp_logEta hz', logEta_add_int, Complex.exp_add, cexp_logEta hz, mul_comm]

lemma eta_half_add_half {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ModularForm.eta ((z + 1) / 2) =
      Complex.exp (Real.pi * Complex.I / 24) * ModularForm.eta z ^ 3 /
        (ModularForm.eta (z / 2) * ModularForm.eta (2 * z)) := by
  have hz2 : z / 2 ∈ upperHalfPlaneSet := by
    simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; linarith
  have h2z : 2 * z ∈ upperHalfPlaneSet := by
    simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im]; simp; linarith
  have hne_z2 : ModularForm.eta (z / 2) ≠ 0 := ModularForm.eta_ne_zero hz2
  have hne_2z : ModularForm.eta (2 * z) ≠ 0 := ModularForm.eta_ne_zero h2z
  rw [eq_div_iff (mul_ne_zero hne_z2 hne_2z)]
  set u : ℂ := qParam 2 z
  have hu_norm : ‖u‖ < 1 := by
    have h1 := UpperHalfPlane.norm_qParam_lt_one 2 ⟨z, hz⟩
    simpa [u] using h1
  have hu2_norm : ‖u ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg u]
  have hu4_norm : ‖u ^ 4‖ < 1 := by
    rw [norm_pow]
    have h2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
      _ < 1 := by nlinarith [sq_nonneg (‖u‖ ^ 2)]
  have hneg_u_norm : ‖-u‖ < 1 := by rwa [norm_neg]
  have hq_z2 : ∀ n : ℕ, ModularForm.eta_q n (z / 2) = u ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1; simp only [u, qParam]; congr 1; push_cast; ring
  have hq_z12 : ∀ n : ℕ, ModularForm.eta_q n ((z + 1) / 2) = (-u) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    simp only [u, qParam]
    have : 2 * Real.pi * Complex.I * ((z + 1) / 2) =
        2 * Real.pi * Complex.I * z / (2 : ℝ) + Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hq_z : ∀ n : ℕ, ModularForm.eta_q n z = (u ^ 2) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    simp only [u, qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq_2z : ∀ n : ℕ, ModularForm.eta_q n (2 * z) = (u ^ 4) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    simp only [u, qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- Infinite-product identity: `∏(1-u^{n+1}) * ∏(1-(-u)^{n+1}) * ∏(1-u^{4(n+1)}) =
  -- (∏(1-u^{2(n+1)}))^3`
  have hm1 := ModularForm.multipliable_one_sub_pow hu_norm
  have hm1n := ModularForm.multipliable_one_sub_pow hneg_u_norm
  have hm2 := ModularForm.multipliable_one_sub_pow hu2_norm
  have hm4 := ModularForm.multipliable_one_sub_pow hu4_norm
  have hm_even : ∀ (w : ℂ), ‖w‖ < 1 → Multipliable (fun k : ℕ => 1 - w ^ (2 * k + 1)) := by
    intro w hw
    apply multipliable_one_add_of_summable (f := fun k => -w ^ (2 * k + 1))
    have hgeom := summable_geometric_of_lt_one (norm_nonneg (w ^ 2))
      (by rw [norm_pow]; nlinarith [norm_nonneg w])
    refine (hgeom.mul_left ‖w‖).congr fun k => ?_
    simp only [norm_neg, norm_pow]
    rw [← pow_mul, ← pow_succ']
  have hm_odd : ∀ (w : ℂ), ‖w‖ < 1 → Multipliable (fun k : ℕ => 1 - w ^ (2 * k + 2)) := by
    intro w hw
    apply multipliable_one_add_of_summable (f := fun k => -w ^ (2 * k + 2))
    have hgeom := (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg (w ^ 2))
        (by rw [norm_pow]; nlinarith [norm_nonneg w]))
    refine hgeom.congr fun k => ?_
    simp only [norm_neg, norm_pow, ← pow_mul]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  have hs1 : (∏' n : ℕ, (1 - u ^ (n + 1))) =
      (∏' k : ℕ, (1 - u ^ (2 * k + 1))) * (∏' k : ℕ, (1 - u ^ (2 * k + 2))) :=
    (tprod_even_mul_odd (f := fun n => 1 - u ^ (n + 1))
      (hm_even u hu_norm) (hm_odd u hu_norm)).symm
  have hs1n : (∏' n : ℕ, (1 - (-u) ^ (n + 1))) =
      (∏' k : ℕ, (1 + u ^ (2 * k + 1))) * (∏' k : ℕ, (1 - u ^ (2 * k + 2))) := by
    have h := (tprod_even_mul_odd (f := fun n => 1 - (-u) ^ (n + 1))
      (hm_even (-u) hneg_u_norm) (hm_odd (-u) hneg_u_norm)).symm
    rw [h]
    congr 1
    · refine tprod_congr fun k => ?_
      rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
    · refine tprod_congr fun k => ?_
      rw [neg_pow, Even.neg_one_pow ⟨k + 1, by omega⟩]; ring
  have hs2 : (∏' n : ℕ, (1 - (u ^ 2) ^ (n + 1))) =
      (∏' k : ℕ, (1 - u ^ (4 * k + 2))) * (∏' k : ℕ, (1 - (u ^ 4) ^ (k + 1))) := by
    have h := (tprod_even_mul_odd (f := fun n => 1 - (u ^ 2) ^ (n + 1))
      (hm_even (u ^ 2) hu2_norm) (hm_odd (u ^ 2) hu2_norm)).symm
    rw [h]
    congr 1
    · refine tprod_congr fun k => ?_; rw [← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]
    · refine tprod_congr fun k => ?_
      rw [← pow_mul, ← pow_mul, show 2 * (2 * k + 2) = 4 * (k + 1) by omega]
  have hpair : (∏' k : ℕ, (1 - u ^ (2 * k + 1))) * (∏' k : ℕ, (1 + u ^ (2 * k + 1))) =
      ∏' k : ℕ, (1 - u ^ (4 * k + 2)) := by
    have hm1p : Multipliable (fun k : ℕ => 1 + u ^ (2 * k + 1)) := by
      refine (hm_even (-u) hneg_u_norm).congr fun k => ?_
      rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
    rw [← (hm_even u hu_norm).tprod_mul hm1p]
    refine tprod_congr fun k => ?_
    have : (u ^ (2 * k + 1)) ^ 2 = u ^ (4 * k + 2) := by
      rw [← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by omega]
    linear_combination -this
  have hodd_eq : (∏' k : ℕ, (1 - u ^ (2 * k + 2))) = ∏' n : ℕ, (1 - (u ^ 2) ^ (n + 1)) := by
    refine tprod_congr fun k => ?_; rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hprod_id :
      (∏' n : ℕ, (1 - (-u) ^ (n + 1))) *
        ((∏' n : ℕ, (1 - u ^ (n + 1))) * (∏' n : ℕ, (1 - (u ^ 4) ^ (n + 1)))) =
      (∏' n : ℕ, (1 - (u ^ 2) ^ (n + 1))) ^ 3 := by
    rw [hs1, hs1n]
    calc ((∏' k, (1 + u ^ (2 * k + 1))) * (∏' k, (1 - u ^ (2 * k + 2)))) *
            (((∏' k, (1 - u ^ (2 * k + 1))) * (∏' k, (1 - u ^ (2 * k + 2)))) *
              (∏' n, (1 - (u ^ 4) ^ (n + 1))))
        = (((∏' k, (1 - u ^ (2 * k + 1))) * (∏' k, (1 + u ^ (2 * k + 1)))) *
            (∏' n, (1 - (u ^ 4) ^ (n + 1)))) *
          (∏' k, (1 - u ^ (2 * k + 2))) ^ 2 := by ring
      _ = ((∏' k, (1 - u ^ (4 * k + 2))) * (∏' n, (1 - (u ^ 4) ^ (n + 1)))) *
          (∏' k, (1 - u ^ (2 * k + 2))) ^ 2 := by rw [hpair]
      _ = (∏' n, (1 - (u ^ 2) ^ (n + 1))) * (∏' n, (1 - (u ^ 2) ^ (n + 1))) ^ 2 := by
          rw [← hs2, hodd_eq]
      _ = (∏' n, (1 - (u ^ 2) ^ (n + 1))) ^ 3 := by ring
  have hq_id : qParam 24 ((z + 1) / 2) * (qParam 24 (z / 2) * qParam 24 (2 * z)) =
      Complex.exp (Real.pi * Complex.I / 24) * (qParam 24 z) ^ 3 := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [ModularForm.eta, hq_z12, hq_z2, hq_2z, hq_z]
  calc (qParam 24 ((z + 1) / 2) * ∏' n, (1 - (-u) ^ (n + 1))) *
          ((qParam 24 (z / 2) * ∏' n, (1 - u ^ (n + 1))) *
            (qParam 24 (2 * z) * ∏' n, (1 - (u ^ 4) ^ (n + 1))))
      = (qParam 24 ((z + 1) / 2) * (qParam 24 (z / 2) * qParam 24 (2 * z))) *
          ((∏' n, (1 - (-u) ^ (n + 1))) *
            ((∏' n, (1 - u ^ (n + 1))) * (∏' n, (1 - (u ^ 4) ^ (n + 1))))) := by ring
    _ = (Complex.exp (Real.pi * Complex.I / 24) * (qParam 24 z) ^ 3) *
          (∏' n, (1 - (u ^ 2) ^ (n + 1))) ^ 3 := by rw [hq_id, hprod_id]
    _ = Complex.exp (Real.pi * Complex.I / 24) *
          (qParam 24 z * ∏' n, (1 - (u ^ 2) ^ (n + 1))) ^ 3 := by ring

noncomputable def hFunc (z : ℂ) : ℂ :=
  ModularForm.eta (2 * z) ^ 2 * ModularForm.eta (z / 2) / ModularForm.eta z ^ 3

noncomputable def hTilde (z : ℂ) : ℂ :=
  ModularForm.eta (z / 2) ^ 2 * ModularForm.eta (2 * z) / ModularForm.eta z ^ 3

noncomputable def lam (z : ℍ) : ℂ := 16 * hFunc z ^ 8

noncomputable def logH (z : ℂ) : ℂ := 2 * logEta (2 * z) + logEta (z / 2) - 3 * logEta z

noncomputable def logHTilde (z : ℂ) : ℂ := 2 * logEta (z / 2) + logEta (2 * z) - 3 * logEta z

noncomputable def gFunc (z : ℍ) : ℂ := Complex.exp ((8 / 5 : ℂ) * logH z)

lemma mem_uhp_two_mul {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 2 * z ∈ upperHalfPlaneSet := by
  simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im]; simp; linarith

lemma mem_uhp_div_two {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z / 2 ∈ upperHalfPlaneSet := by
  simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; linarith

lemma mem_uhp_neg_one_div {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : -1 / z ∈ upperHalfPlaneSet := by
  have hS := (ModularGroup.S • (⟨z, hz⟩ : ℍ)).im_pos
  have hcoe : ((ModularGroup.S • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) = -1 / z := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]
  change 0 < (-1 / z).im
  rw [← hcoe]
  exact hS

lemma cexp_logH {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : Complex.exp (logH z) = hFunc z := by
  simp only [logH, hFunc, Complex.exp_sub, Complex.exp_add]
  have h1 : Complex.exp (2 * logEta (2 * z)) = ModularForm.eta (2 * z) ^ 2 := by
    rw [show (2 : ℂ) * logEta (2 * z) = ((2 : ℕ) : ℂ) * logEta (2 * z) by norm_num,
      Complex.exp_nat_mul, cexp_logEta (mem_uhp_two_mul hz)]
  have h2 : Complex.exp (3 * logEta z) = ModularForm.eta z ^ 3 := by
    rw [show (3 : ℂ) * logEta z = ((3 : ℕ) : ℂ) * logEta z by norm_num,
      Complex.exp_nat_mul, cexp_logEta hz]
  rw [h1, h2, cexp_logEta (mem_uhp_div_two hz)]

lemma cexp_logHTilde {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : Complex.exp (logHTilde z) = hTilde z :=
  by
  simp only [logHTilde, hTilde, Complex.exp_sub, Complex.exp_add]
  have h1 : Complex.exp (2 * logEta (z / 2)) = ModularForm.eta (z / 2) ^ 2 := by
    rw [show (2 : ℂ) * logEta (z / 2) = ((2 : ℕ) : ℂ) * logEta (z / 2) by norm_num,
      Complex.exp_nat_mul, cexp_logEta (mem_uhp_div_two hz)]
  have h2 : Complex.exp (3 * logEta z) = ModularForm.eta z ^ 3 := by
    rw [show (3 : ℂ) * logEta z = ((3 : ℕ) : ℂ) * logEta z by norm_num,
      Complex.exp_nat_mul, cexp_logEta hz]
  rw [h1, h2, cexp_logEta (mem_uhp_two_mul hz)]

lemma gFunc_ne_zero (z : ℍ) : gFunc z ≠ 0 := Complex.exp_ne_zero _

lemma gFunc_pow_five (z : ℍ) : 16 * gFunc z ^ 5 = lam z := by
  simp only [gFunc, lam, ← Complex.exp_nat_mul]
  have h1 : ((5 : ℕ) : ℂ) * ((8 / 5 : ℂ) * logH z) = ((8 : ℕ) : ℂ) * logH z := by push_cast; ring
  rw [h1, Complex.exp_nat_mul, cexp_logH z.im_pos]

lemma differentiableOn_logH : DifferentiableOn ℂ logH upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun z => logEta (2 * z)) upperHalfPlaneSet :=
    differentiableOn_logEta.comp (differentiable_id.const_mul 2).differentiableOn
      fun _ hz => mem_uhp_two_mul hz
  have h2 : DifferentiableOn ℂ (fun z => logEta (z / 2)) upperHalfPlaneSet :=
    differentiableOn_logEta.comp (differentiable_id.div_const 2).differentiableOn
      fun _ hz => mem_uhp_div_two hz
  exact ((h1.const_mul 2).add h2).sub (differentiableOn_logEta.const_mul 3)

lemma differentiableOn_logHTilde : DifferentiableOn ℂ logHTilde upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun z => logEta (2 * z)) upperHalfPlaneSet :=
    differentiableOn_logEta.comp (differentiable_id.const_mul 2).differentiableOn
      fun _ hz => mem_uhp_two_mul hz
  have h2 : DifferentiableOn ℂ (fun z => logEta (z / 2)) upperHalfPlaneSet :=
    differentiableOn_logEta.comp (differentiable_id.div_const 2).differentiableOn
      fun _ hz => mem_uhp_div_two hz
  exact ((h2.const_mul 2).add h1).sub (differentiableOn_logEta.const_mul 3)

lemma gFunc_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gFunc := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ => Complex.exp ((8 / 5 : ℂ) * logH z))
    ((differentiableOn_logH.const_mul _).cexp) fun z hz => ?_
  simp [gFunc, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma lam_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) lam := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hg := UpperHalfPlane.mdifferentiable_iff.mp gFunc_mdiff
  have hfun : lam ∘ UpperHalfPlane.ofComplex =
      fun z => (16 : ℂ) * (gFunc ∘ UpperHalfPlane.ofComplex) z ^ 5 := by
    ext z; exact (gFunc_pow_five (ofComplex z)).symm
  rw [hfun]
  exact (hg.pow 5).const_mul 16

lemma logH_add_two (z : ℂ) : logH (z + 2) = logH z + 2 * Real.pi * Complex.I / 8 := by
  simp only [logH]
  have h1 : 2 * (z + 2) = 2 * z + ((4 : ℤ) : ℂ) := by push_cast; ring
  have h2 : (z + 2) / 2 = z / 2 + ((1 : ℤ) : ℂ) := by push_cast; ring
  have h3 : z + 2 = z + ((2 : ℤ) : ℂ) := by push_cast; ring
  rw [h1, h2, h3, logEta_add_int, logEta_add_int, logEta_add_int]
  push_cast; ring

lemma logHTilde_add_two (z : ℂ) : logHTilde (z + 2) = logHTilde z := by
  simp only [logHTilde]
  have h1 : 2 * (z + 2) = 2 * z + ((4 : ℤ) : ℂ) := by push_cast; ring
  have h2 : (z + 2) / 2 = z / 2 + ((1 : ℤ) : ℂ) := by push_cast; ring
  have h3 : z + 2 = z + ((2 : ℤ) : ℂ) := by push_cast; ring
  rw [h1, h2, h3, logEta_add_int, logEta_add_int, logEta_add_int]
  push_cast; ring

lemma csqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [_root_.sqrt_eq_exp hz, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
  rw [this, Complex.exp_log hz]

lemma csqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  rw [_root_.sqrt_eq_exp hz]
  exact Complex.exp_ne_zero _

lemma hFunc_neg_one_div_sq {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    hFunc (-1 / z) ^ 2 = (1 / 2 : ℂ) * hTilde z ^ 2 := by
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [UpperHalfPlane.upperHalfPlaneSet] at hz
  have hη1 : ModularForm.eta (-1 / z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
    simpa [Function.comp_def] using ModularForm.eta_comp_eq_csqrt_I_inv hz
  have hη2 : ModularForm.eta (-1 / (z / 2)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (z / 2) * ModularForm.eta (z / 2)) := by
    simpa [Function.comp_def] using ModularForm.eta_comp_eq_csqrt_I_inv (mem_uhp_div_two hz)
  have hη3 : ModularForm.eta (-1 / (2 * z)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * z) * ModularForm.eta (2 * z)) := by
    simpa [Function.comp_def] using ModularForm.eta_comp_eq_csqrt_I_inv (mem_uhp_two_mul hz)
  have h2eq : 2 * (-1 / z) = -1 / (z / 2) := by field_simp [hz_ne]
  have hdeq : (-1 / z) / 2 = -1 / (2 * z) := by field_simp [hz_ne]
  have hne_sI : Complex.sqrt Complex.I ≠ 0 := csqrt_ne_zero Complex.I_ne_zero
  have hne_ηz : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz
  simp only [hFunc, hTilde, h2eq, hdeq, hη1, hη2, hη3, div_pow, mul_pow]
  have hs2 : Complex.sqrt (2 * z) ^ 2 = 2 * z := csqrt_sq (mul_ne_zero (by norm_num) hz_ne)
  have hs3 : Complex.sqrt z ^ 6 = z ^ 3 := by
    calc Complex.sqrt z ^ 6 = (Complex.sqrt z ^ 2) ^ 3 := by ring
      _ = z ^ 3 := by rw [csqrt_sq hz_ne]
  have hpow4 : (((Complex.sqrt Complex.I)⁻¹) ^ 2) ^ 2 = ((Complex.sqrt Complex.I)⁻¹) ^ 4 := by ring
  have hpow6 : (((Complex.sqrt Complex.I)⁻¹) ^ 3) ^ 2 = ((Complex.sqrt Complex.I)⁻¹) ^ 6 := by ring
  have hpow_z2 : (Complex.sqrt (z / 2) ^ 2) ^ 2 = (z / 2) ^ 2 := by
    rw [csqrt_sq (div_ne_zero hz_ne (by norm_num))]
  have hpow_z3 : (Complex.sqrt z ^ 3) ^ 2 = z ^ 3 := by
    calc (Complex.sqrt z ^ 3) ^ 2 = Complex.sqrt z ^ 6 := by ring
      _ = z ^ 3 := hs3
  rw [hpow4, hpow6, hpow_z2, hs2, hpow_z3]
  field_simp [hne_sI, hz_ne, hne_ηz]

lemma logH_neg_one_div_sub_logHTilde_const :
    ∃ c₀ : ℂ, ∀ z ∈ upperHalfPlaneSet, logH (-1 / z) - logHTilde z = c₀ := by
  let φ : ℂ → ℂ := fun z => logH (-1 / z) - logHTilde z
  have hφ_diff : DifferentiableOn ℂ φ upperHalfPlaneSet := by
    have hinv : DifferentiableOn ℂ (fun z : ℂ => -1 / z) upperHalfPlaneSet :=
      (differentiableOn_const (-1 : ℂ)).div differentiableOn_id fun z hz =>
        fun h0 => by rw [h0] at hz; simp [UpperHalfPlane.upperHalfPlaneSet] at hz
    exact (differentiableOn_logH.comp hinv fun _ hz => mem_uhp_neg_one_div hz).sub
      differentiableOn_logHTilde
  have hexp_const : ∀ z ∈ upperHalfPlaneSet, Complex.exp (2 * φ z) = (1 / 2 : ℂ) := by
    intro z hz
    have h1 : Complex.exp (2 * φ z) = (Complex.exp (φ z)) ^ 2 := by
      rw [show (2 : ℂ) * φ z = ((2 : ℕ) : ℂ) * φ z by norm_num, Complex.exp_nat_mul]
    rw [h1, show φ z = logH (-1 / z) - logHTilde z from rfl, Complex.exp_sub,
      cexp_logH (mem_uhp_neg_one_div hz), cexp_logHTilde hz, div_pow, hFunc_neg_one_div_sq hz]
    have hne : hTilde z ≠ 0 := by
      simp only [hTilde]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero (mem_uhp_div_two hz)))
        (ModularForm.eta_ne_zero (mem_uhp_two_mul hz)))
        (pow_ne_zero 3 (ModularForm.eta_ne_zero hz))
    field_simp [hne]
  have hderiv : ∀ z ∈ upperHalfPlaneSet, deriv φ z = 0 := by
    intro z hz
    have h1 : HasDerivAt (fun w => Complex.exp (2 * φ w))
        (Complex.exp (2 * φ z) * (2 * deriv φ z)) z := by
      have hφz :=
        (hφ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
      simpa [mul_comm] using (hφz.const_mul (2 : ℂ)).cexp
    have h2 : HasDerivAt (fun w => Complex.exp (2 * φ w)) 0 z :=
      (hasDerivAt_const z (1 / 2 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz) hexp_const)
    have h3 : Complex.exp (2 * φ z) * (2 * deriv φ z) = 0 := h1.unique h2
    have h4 := (mul_eq_zero.mp h3).resolve_left (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  exact UpperHalfPlane.isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    isPreconnected_upperHalfPlaneSet hφ_diff hderiv

lemma modular_S_inv : ModularGroup.S⁻¹ = -ModularGroup.S := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  change (ModularGroup.S.1 * (-ModularGroup.S).1) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  rw [Matrix.SpecialLinearGroup.coe_neg]
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

def matA : SL(2, ℤ) := ModularGroup.T ^ 2
def matB : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ 2 * ModularGroup.S⁻¹

lemma matA_val : matA.1 = !![1, 2; 0, 1] := by
  rw [matA, sq, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma matB_val : matB.1 = !![1, 0; -2, 1] := by
  rw [matB, modular_S_inv, sq]
  change ((ModularGroup.S.1 * (ModularGroup.T.1 * ModularGroup.T.1)) * (-ModularGroup.S).1) = _
  rw [Matrix.SpecialLinearGroup.coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma matA_zpow_val (k : ℤ) : (matA ^ k).1 = !![1, 2 * k; 0, 1] := by
  have hnat : ∀ n : ℕ, (matA ^ n).1 = !![1, 2 * (n : ℤ); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ]
      change (matA ^ n).1 * matA.1 = _
      rw [ih, matA_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : (matA ^ (n + 1))⁻¹ = ⟨!![1, -(2 * ((n + 1 : ℕ) : ℤ)); 0, 1], by
        simp [Matrix.det_fin_two]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext i j
      change ((matA ^ (n + 1)).1 * !![1, -(2 * ((n + 1 : ℕ) : ℤ)); 0, 1]) i j = (1
        : Matrix _ _ _) i j
      rw [hnat (n + 1)]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.negSucc_eq]
    ring

lemma matB_zpow_val (k : ℤ) : (matB ^ k).1 = !![1, 0; -2 * k, 1] := by
  have hnat : ∀ n : ℕ, (matB ^ n).1 = !![1, 0; -2 * (n : ℤ), 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ]
      change (matB ^ n).1 * matB.1 = _
      rw [ih, matB_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : (matB ^ (n + 1))⁻¹ = ⟨!![1, 0; 2 * ((n + 1 : ℕ) : ℤ), 1], by
        simp [Matrix.det_fin_two]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext i j
      change ((matB ^ (n + 1)).1 * !![1, 0; 2 * ((n + 1 : ℕ) : ℤ), 1]) i j = (1 : Matrix _ _ _) i j
      rw [hnat (n + 1)]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.negSucc_eq]
    ring

noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma gFunc_matA (z : ℍ) : gFunc (matA • z) = zeta5 * gFunc z := by
  have hcoe : ((matA • z : ℍ) : ℂ) = (z : ℂ) + 2 := by
    have := UpperHalfPlane.modular_T_zpow_smul z 2
    change ModularGroup.T ^ (2 : ℕ) • z = (2 : ℝ) +ᵥ z at this
    rw [show matA = ModularGroup.T ^ 2 from rfl, this, UpperHalfPlane.coe_vadd]
    push_cast; ring
  simp only [gFunc, zeta5, hcoe, logH_add_two]
  rw [mul_add, Complex.exp_add, mul_comm]
  congr 1; congr 1; ring

lemma gFunc_matB (z : ℍ) : gFunc (matB • z) = gFunc z := by
  obtain ⟨c₀, hc₀⟩ := logH_neg_one_div_sub_logHTilde_const
  have hS_inv : ModularGroup.S⁻¹ • z = ModularGroup.S • z := by
    rw [modular_S_inv, ModularGroup.sl_moeb, show ((-ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      -(ModularGroup.S
        : GL (Fin 2) ℝ) by ext i j; simp, UpperHalfPlane.neg_smul, ← ModularGroup.sl_moeb]
  have hcoe_S : ∀ w : ℍ, ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := fun w => by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]
  have hcoe_A : ∀ w : ℍ, ((matA • w : ℍ) : ℂ) = (w : ℂ) + 2 := fun w => by
    have := UpperHalfPlane.modular_T_zpow_smul w 2
    change ModularGroup.T ^ (2 : ℕ) • w = (2 : ℝ) +ᵥ w at this
    rw [show matA = ModularGroup.T ^ 2 from rfl, this, UpperHalfPlane.coe_vadd]
    push_cast; ring
  have hB : matB • z = ModularGroup.S • (matA • (ModularGroup.S • z)) := by
    simp only [matB, show ModularGroup.T ^ 2 = matA from rfl, mul_smul, hS_inv]
  have hlog : logH ((matB • z : ℍ) : ℂ) = logH (z : ℂ) := by
    rw [hB, hcoe_S, hcoe_A, hcoe_S]
    have h1 := hc₀ (-1 / (z : ℂ) + 2) (by
      have := mem_uhp_neg_one_div z.im_pos
      simpa [UpperHalfPlane.upperHalfPlaneSet] using this)
    have h2 := hc₀ (-1 / (z : ℂ)) (mem_uhp_neg_one_div z.im_pos)
    have hz_ne : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
    have hinv2 : -1 / (-1 / (z : ℂ)) = (z : ℂ) := by field_simp [hz_ne]
    rw [hinv2] at h2
    rw [logHTilde_add_two] at h1
    linear_combination h1 - h2
  simp only [gFunc, hlog]

lemma matA_mem_Gamma2 : matA ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem, matA_val]
  decide

lemma matB_mem_Gamma2 : matB ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem, matB_val]
  decide

lemma neg_one_mem_Gamma2 : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

/-- Euclidean descent proving `Γ(2) = ⟨matA, matB, -1⟩`. -/
lemma Gamma2_eq_closure :
    CongruenceSubgroup.Gamma 2 = Subgroup.closure ({matA, matB, (-1 : SL(2, ℤ))} : Set SL(2, ℤ)) :=
      by
  let H : Subgroup SL(2, ℤ) := Subgroup.closure ({matA, matB, (-1 : SL(2, ℤ))} : Set SL(2, ℤ))
  have hH_le : H ≤ CongruenceSubgroup.Gamma 2 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact matA_mem_Gamma2
    · exact matB_mem_Gamma2
    · exact neg_one_mem_Gamma2
  refine le_antisymm ?_ hH_le
  have hA_H : matA ∈ H := Subgroup.subset_closure (by simp)
  have hB_H : matB ∈ H := Subgroup.subset_closure (by simp)
  have hneg_H : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  -- Strong induction on `(M.1 0 0).natAbs + (M.1 1 0).natAbs`!
  suffices h : ∀ (N : ℕ) (M : SL(2, ℤ)), M ∈ CongruenceSubgroup.Gamma 2 →
      (M.1 0 0).natAbs + (M.1 1 0).natAbs = N → M ∈ H by
    intro M hM; exact h _ M hM rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M hM hN
    have hM2 := CongruenceSubgroup.Gamma_mem.mp hM
    set a : ℤ := M.1 0 0
    set b : ℤ := M.1 0 1
    set c : ℤ := M.1 1 0
    set d : ℤ := M.1 1 1
    have ha_odd : a % 2 = 1 := by
      have : (a : ZMod 2) = 1 := hM2.1
      have hdvd : (2 : ℤ) ∣ a - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 2).mp (by
        push_cast; rw [this]; ring)
      omega
    have hb_even : b % 2 = 0 := by
      have : (b : ZMod 2) = 0 := hM2.2.1
      have hdvd : (2 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp this
      omega
    have hc_even : c % 2 = 0 := by
      have : (c : ZMod 2) = 0 := hM2.2.2.1
      have hdvd : (2 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp this
      omega
    have hdet : a * d - b * c = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two] at h
      exact h
    by_cases hc0 : c = 0
    · rw [hc0, mul_zero, sub_zero] at hdet
      have had := Int.eq_one_or_neg_one_of_mul_eq_one hdet
      set k : ℤ := b / 2
      have hbk : b = 2 * k := by omega
      rcases had with ha1 | han1
      · have hd1 : d = 1 := by nlinarith
        have hMeq : M = matA ^ k := by
          ext i j; rw [matA_zpow_val k]
          fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hbk, hc0, hd1]
        rw [hMeq]; exact H.zpow_mem hA_H k
      · have hdn1 : d = -1 := by nlinarith
        have hMeq : M = (-1 : SL(2, ℤ)) * matA ^ (-k) := by
          ext i j
          change M.1 i j = ((-1 : SL(2, ℤ)).1 * (matA ^ (-k)).1) i j
          rw [matA_zpow_val (-k)]
          fin_cases i <;> fin_cases j <;>
            simp [a, b, c, d, han1, hbk, hc0, hdn1, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hMeq]; exact H.mul_mem hneg_H (H.zpow_mem hA_H (-k))
    · have ha0 : a ≠ 0 := by omega
      have hne_abs : a.natAbs ≠ c.natAbs := by omega
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · -- `|a| < |c|`: reduce `c` modulo `2 * |a|` using `matB ^ k * M`!
        set m : ℤ := (a.natAbs : ℤ)
        have hm_pos : 0 < m := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha0)
        set q : ℤ := c / (2 * m)
        set r : ℤ := c % (2 * m)
        have hr0 : 0 ≤ r := Int.emod_nonneg c (by omega)
        have hr_lt : r < 2 * m := Int.emod_lt_of_pos c (by omega)
        have hcr : 2 * m * q + r = c := Int.mul_ediv_add_emod c (2 * m)
        have hr_ne_m : r ≠ m := by
          have hr_even : r % 2 = 0 := by
            have : r = c - 2 * (m * q) := by linarith
            omega
          have hm_odd : m % 2 = 1 := by simp only [m]; omega
          omega
        -- Pick `t : ℤ` so `|c - 2 * t * m| < m`, then `k := if 0 < a then t else -t` so `2*k*a =
        -- 2*t*m`.
        let t : ℤ := if r < m then q else q + 1
        let k : ℤ := if 0 < a then t else -t
        have hka : 2 * k * a = 2 * t * m := by
          by_cases ha_pos : 0 < a
          · have hma : m = a := by simp only [m]; omega
            simp only [k, ha_pos, ↓reduceIte, hma]
          · have hma : m = -a := by simp only [m]; omega
            simp only [k, ha_pos, ↓reduceIte, hma]; ring
        have hc'_abs : (c - 2 * k * a).natAbs < a.natAbs := by
          rw [hka]
          by_cases hrm : r < m
          · have : c - 2 * t * m = r := by simp only [t, hrm, ↓reduceIte]; linarith
            rw [this]; omega
          · have : c - 2 * t * m = r - 2 * m := by simp only [t, hrm, ↓reduceIte]; linarith
            rw [this]; omega
        let M' : SL(2, ℤ) := matB ^ k * M
        have hM'_mem : M' ∈ CongruenceSubgroup.Gamma 2 :=
          (CongruenceSubgroup.Gamma 2).mul_mem ((CongruenceSubgroup.Gamma 2).zpow_mem
            matB_mem_Gamma2 k) hM
        have hM'00 : M'.1 0 0 = a := by
          change ((matB ^ k).1 * M.1) 0 0 = a
          rw [matB_zpow_val k]; simp [a, Matrix.mul_apply, Fin.sum_univ_two]
        have hM'10 : M'.1 1 0 = c - 2 * k * a := by
          change ((matB ^ k).1 * M.1) 1 0 = c - 2 * k * a
          rw [matB_zpow_val k]; simp [a, c, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hlt_N : (M'.1 0 0).natAbs + (M'.1 1 0).natAbs < N := by
          rw [hM'00, hM'10, ← hN]; omega
        have hM'_H : M' ∈ H := ih _ hlt_N M' hM'_mem rfl
        have hMeq : M = matB ^ (-k) * M' := by simp [M', ← mul_assoc]
        rw [hMeq]; exact H.mul_mem (H.zpow_mem hB_H (-k)) hM'_H
      · -- `|c| < |a|`: reduce `a` modulo `2 * |c|` using `matA ^ (-k) * M`!
        set m : ℤ := (c.natAbs : ℤ)
        have hm_pos : 0 < m := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hc0)
        set q : ℤ := a / (2 * m)
        set r : ℤ := a % (2 * m)
        have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
        have hr_lt : r < 2 * m := Int.emod_lt_of_pos a (by omega)
        have har : 2 * m * q + r = a := Int.mul_ediv_add_emod a (2 * m)
        have hr_ne_m : r ≠ m := by
          have hr_odd : r % 2 = 1 := by
            have : r = a - 2 * (m * q) := by linarith
            omega
          have hm_even : m % 2 = 0 := by simp only [m]; omega
          omega
        let t : ℤ := if r < m then q else q + 1
        let k : ℤ := if 0 < c then t else -t
        have hkc : 2 * k * c = 2 * t * m := by
          by_cases hc_pos : 0 < c
          · have hmc : m = c := by simp only [m]; omega
            simp only [k, hc_pos, ↓reduceIte, hmc]
          · have hmc : m = -c := by simp only [m]; omega
            simp only [k, hc_pos, ↓reduceIte, hmc]; ring
        have ha'_abs : (a - 2 * k * c).natAbs < c.natAbs := by
          rw [hkc]
          by_cases hrm : r < m
          · have : a - 2 * t * m = r := by simp only [t, hrm, ↓reduceIte]; linarith
            rw [this]; omega
          · have : a - 2 * t * m = r - 2 * m := by simp only [t, hrm, ↓reduceIte]; linarith
            rw [this]; omega
        let M' : SL(2, ℤ) := matA ^ (-k) * M
        have hM'_mem : M' ∈ CongruenceSubgroup.Gamma 2 :=
          (CongruenceSubgroup.Gamma 2).mul_mem ((CongruenceSubgroup.Gamma 2).zpow_mem
            matA_mem_Gamma2 (-k)) hM
        have hM'00 : M'.1 0 0 = a - 2 * k * c := by
          change ((matA ^ (-k)).1 * M.1) 0 0 = a - 2 * k * c
          rw [matA_zpow_val (-k)]; simp [a, c, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hM'10 : M'.1 1 0 = c := by
          change ((matA ^ (-k)).1 * M.1) 1 0 = c
          rw [matA_zpow_val (-k)]; simp [c, Matrix.mul_apply, Fin.sum_univ_two]
        have hlt_N : (M'.1 0 0).natAbs + (M'.1 1 0).natAbs < N := by
          rw [hM'00, hM'10, ← hN]; omega
        have hM'_H : M' ∈ H := ih _ hlt_N M' hM'_mem rfl
        have hMeq : M = matA ^ k * M' := by simp [M', ← mul_assoc]
        rw [hMeq]; exact H.mul_mem (H.zpow_mem hA_H k) hM'_H

lemma mdifferentiable_sl2z_smul (γ : SL(2, ℤ)) : MDiff (fun z : ℍ => γ • z) := by
  have hfun : (fun z : ℍ => γ • z) = fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ γ) • z :=
    funext fun z => ModularGroup.sl_moeb γ z
  rw [hfun]
  refine UpperHalfPlane.mdifferentiable_smul ?_
  have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by
    change (γ.1.map (Int.castRingHom ℝ)).det = 1
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    have h := γ.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  linarith

lemma lam_gamma2_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    lam (γ • z) = lam z := by
  let K : Subgroup SL(2, ℤ) :=
    { carrier := {σ : SL(2, ℤ) | ∀ w : ℍ, lam (σ • w) = lam w}
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ w => by rw [mul_smul, h₁, h₂]
      one_mem' := fun w => by rw [one_smul]
      inv_mem' := fun {σ} h w => by
        have h1 := h (σ⁻¹ • w)
        rw [← mul_smul, mul_inv_cancel, one_smul] at h1
        exact h1.symm }
  have hle : CongruenceSubgroup.Gamma 2 ≤ K := by
    rw [Gamma2_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · intro w
      rw [← gFunc_pow_five, ← gFunc_pow_five, gFunc_matA, mul_pow]
      have hz5 : zeta5 ^ 5 = 1 := by
        simp only [zeta5, ← Complex.exp_nat_mul]
        have : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I]
      rw [hz5, one_mul]
    · intro w
      rw [← gFunc_pow_five, ← gFunc_pow_five, gFunc_matB]
    · intro w
      have : (-1 : SL(2, ℤ)) • w = w := by
        rw [ModularGroup.sl_moeb, show ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 by ext i j; simp,
          UpperHalfPlane.neg_smul, one_smul]
      rw [this]
  exact hle hγ z

lemma gFunc_gamma2_const_ratio {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    ∃ c : ℂ, c ^ 5 = 1 ∧ ∀ z : ℍ, gFunc (γ • z) = c * gFunc z := by
  let φ : ℂ → ℂ :=
    fun w => gFunc (γ • UpperHalfPlane.ofComplex w) / gFunc (UpperHalfPlane.ofComplex w)
  have hφ_diff : DifferentiableOn ℂ φ upperHalfPlaneSet := by
    have hg1 : MDiff (fun z : ℍ => gFunc (γ • z)) :=
      gFunc_mdiff.comp (mdifferentiable_sl2z_smul γ)
    exact (UpperHalfPlane.mdifferentiable_iff.mp hg1).div
      (UpperHalfPlane.mdifferentiable_iff.mp gFunc_mdiff) fun w _ => gFunc_ne_zero _
  have hφ_pow5 : ∀ w ∈ upperHalfPlaneSet, φ w ^ 5 = 1 := by
    intro w _
    simp only [φ, div_pow]
    have h16 : (16 : ℂ) * gFunc (γ • ofComplex w) ^ 5 = (16 : ℂ) * gFunc (ofComplex w) ^ 5 := by
      rw [gFunc_pow_five, gFunc_pow_five, lam_gamma2_invariant hγ]
    have h5 : gFunc (γ • ofComplex w) ^ 5 = gFunc (ofComplex w) ^ 5 :=
      mul_left_cancel₀ (by norm_num) h16
    rw [h5, div_self (pow_ne_zero 5 (gFunc_ne_zero _))]
  have hderiv : ∀ w ∈ upperHalfPlaneSet, deriv φ w = 0 := by
    intro w hw
    have hφw :=
      (hφ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
    have h1 := hφw.pow 5
    have h2 : HasDerivAt (φ ^ 5) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw) hφ_pow5)
    have h3 : ((5 : ℕ) : ℂ) * φ w ^ (5 - 1) * deriv φ w = 0 := h1.unique h2
    have hφne : φ w ≠ 0 := div_ne_zero (gFunc_ne_zero _) (gFunc_ne_zero _)
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hφne))
  obtain ⟨c, hc⟩ := UpperHalfPlane.isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    isPreconnected_upperHalfPlaneSet hφ_diff hderiv
  have hc5 : c ^ 5 = 1 := by
    rw [← hc Complex.I (by simp [UpperHalfPlane.upperHalfPlaneSet])]
    exact hφ_pow5 Complex.I (by simp [UpperHalfPlane.upperHalfPlaneSet])
  refine ⟨c, hc5, fun z => ?_⟩
  have h1 := hc (z : ℂ) z.im_pos
  simp only [φ, UpperHalfPlane.ofComplex_apply] at h1
  exact (div_eq_iff (gFunc_ne_zero z)).mp h1

noncomputable def chi : CongruenceSubgroup.Gamma 2 →* ℂˣ where
  toFun γ := Units.mk0 (gFunc (γ.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I)
    (div_ne_zero (gFunc_ne_zero _) (gFunc_ne_zero _))
  map_one' := by ext; simp [gFunc_ne_zero]
  map_mul' γ₁ γ₂ := by
    ext
    obtain ⟨c₁, _, hc₁⟩ := gFunc_gamma2_const_ratio γ₁.2
    obtain ⟨c₂, _, hc₂⟩ := gFunc_gamma2_const_ratio γ₂.2
    have h1 : gFunc (γ₁.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c₁ := by
      rw [hc₁, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]
    have h2 : gFunc (γ₂.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c₂ := by
      rw [hc₂, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]
    have h12 : gFunc ((γ₁ * γ₂).1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c₁ * c₂ := by
      change gFunc ((γ₁.1 * γ₂.1) • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c₁ * c₂
      rw [mul_smul, hc₁, hc₂, ← mul_assoc, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]
    change gFunc ((γ₁ * γ₂).1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I =
      (gFunc (γ₁.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I) *
        (gFunc (γ₂.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I)
    rw [h1, h2, h12]

lemma gFunc_gamma2_eq_chi (γ : CongruenceSubgroup.Gamma 2) (z : ℍ) :
    gFunc (γ.1 • z) = (chi γ : ℂ) * gFunc z := by
  obtain ⟨c, _, hc⟩ := gFunc_gamma2_const_ratio γ.2
  have hchi : (chi γ : ℂ) = c := by
    change gFunc (γ.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c
    rw [hc, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]
  rw [hchi, hc z]

lemma chi_pow_five (γ : CongruenceSubgroup.Gamma 2) : (chi γ : ℂ) ^ 5 = 1 := by
  obtain ⟨c, hc5, hc⟩ := gFunc_gamma2_const_ratio γ.2
  have hchi : (chi γ : ℂ) = c := by
    change gFunc (γ.1 • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = c
    rw [hc, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]
  rw [hchi]; exact hc5

lemma chi_matA : (chi ⟨matA, matA_mem_Gamma2⟩ : ℂ) = zeta5 := by
  change gFunc (matA • UpperHalfPlane.I) / gFunc UpperHalfPlane.I = zeta5
  rw [gFunc_matA, mul_div_cancel_right₀ _ (gFunc_ne_zero _)]

lemma zeta5_pow_eq_one_iff (m : ℕ) : zeta5 ^ m = 1 ↔ 5 ∣ m := by
  constructor
  · intro hm
    simp only [zeta5, ← Complex.exp_nat_mul] at hm
    rw [Complex.exp_eq_one_iff] at hm
    obtain ⟨k, hk⟩ := hm
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
    have h5 : (m : ℂ) = 5 * (k : ℂ) := by
      have h1 : ((m : ℂ) / 5 - (k : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
        linear_combination hk
      have h2 := (mul_eq_zero.mp h1).resolve_right hpi
      linear_combination 5 * h2
    have h5z : (m : ℤ) = 5 * k := by exact_mod_cast h5
    have hk0 : 0 ≤ k := by omega
    exact ⟨k.toNat, by omega⟩
  · rintro ⟨k, rfl⟩
    simp only [zeta5, ← Complex.exp_nat_mul]
    have : ((5 * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) =
        (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- Our explicit finite-index noncongruence subgroup `Γ = ker(χ) ≤ Γ(2) ≤ SL(2, ℤ)` of index 30. -/
noncomputable def gammaNC : Subgroup SL(2, ℤ) :=
  chi.ker.map (CongruenceSubgroup.Gamma 2).subtype

lemma mem_gammaNC_iff {γ : SL(2, ℤ)} :
    γ ∈ gammaNC ↔ ∃ hγ : γ ∈ CongruenceSubgroup.Gamma 2, chi ⟨γ, hγ⟩ = 1 := by
  simp only [gammaNC, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hchi, rfl⟩; exact ⟨hx, hchi⟩
  · rintro ⟨hγ, hchi⟩; exact ⟨⟨γ, hγ⟩, hchi, rfl⟩

lemma gammaNC_le_Gamma2 : gammaNC ≤ CongruenceSubgroup.Gamma 2 := by
  intro γ hγ; exact (mem_gammaNC_iff.mp hγ).1

abbrev slMod (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

lemma slMod_val (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    (slMod N γ).1 i j = (γ.1 i j : ZMod N) :=
  rfl

/-- Key 15-line arithmetic proof that `gammaNC` is NOT a congruence subgroup! -/
lemma not_isCongruenceSubgroup_gammaNC : ¬ OMA.S_mo_221018.IsCongruenceSubgroup gammaNC := by
  rintro ⟨N, hN_pos, hN_le⟩
  -- Factor `2 * N = 2 ^ a * M` with `M` odd and `a ≥ 1`.
  let a : ℕ := (2 * N).factorization 2
  let M : ℕ := 2 * N / 2 ^ a
  have h2N_ne : 2 * N ≠ 0 := by omega
  have ha_pos : 1 ≤ a := by
    have hdvd2 : 2 ∣ 2 * N := ⟨N, rfl⟩
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two h2N_ne).mp hdvd2
    exact this
  have hpow_dvd : 2 ^ a ∣ 2 * N := Nat.ordProj_dvd (2 * N) 2
  have h2N_eq : 2 ^ a * M = 2 * N := Nat.mul_div_cancel' hpow_dvd
  have hM_odd : Odd M := by
    rw [Nat.odd_iff]
    by_contra h
    have h2dvd : 2 ∣ M := by omega
    have hpow1 : 2 ^ (a + 1) ∣ 2 * N := by
      rw [pow_succ, ← h2N_eq]
      exact mul_dvd_mul_left (2 ^ a) h2dvd
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2N_ne).mp hpow1
    omega
  have hM_pos : 0 < M := by rcases hM_odd with ⟨k, hk⟩; omega
  -- Explicit matrix `D̃ = !![d, 2*M; 2*M*w, u] ∈ Γ(2)` with `d = 2 + M` (odd, coprime to `4*M^2`).
  let d : ℤ := 2 + (M : ℤ)
  have hcop : IsCoprime d ((2 * (M : ℤ)) ^ 2) := by
    have hcop2 : IsCoprime d 2 := by
      rcases hM_odd with ⟨k, hk⟩
      refine ⟨1, -(1 + (k : ℤ)), ?_⟩
      simp only [d, hk]; push_cast; ring
    have hcopM : IsCoprime d (M : ℤ) := by
      rcases hM_odd with ⟨k, hk⟩
      refine ⟨1 + (k : ℤ), -((k : ℤ) + 2), ?_⟩
      simp only [d, hk]; push_cast; ring
    have hcop2M : IsCoprime d (2 * (M : ℤ)) := hcop2.mul_right hcopM
    exact hcop2M.pow_right
  obtain ⟨u, w_neg, huw⟩ := hcop
  set w : ℤ := -w_neg
  have hdetD : d * u - (2 * (M : ℤ)) * (2 * (M : ℤ) * w) = 1 := by
    have : d * u + (2 * (M : ℤ)) ^ 2 * w_neg = 1 := by linear_combination huw
    linear_combination this
  let D : SL(2, ℤ) := ⟨!![d, 2 * (M : ℤ); 2 * (M : ℤ) * w, u], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact hdetD⟩
  have hD_mem : D ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]
    have h20 : (2 : ZMod 2) = 0 := by decide
    have hd_mod2 : (d : ZMod 2) = 1 := by
      rcases hM_odd with ⟨k, hk⟩
      have : d = 1 + 2 * (1 + (k : ℤ)) := by simp only [d, hk]; push_cast; ring
      rw [this]; push_cast; rw [h20]; ring
    have hu_mod2 : (u : ZMod 2) = 1 := by
      have h1 : ((d * u - (2 * (M : ℤ)) * (2 * (M : ℤ) * w) : ℤ) : ZMod 2) = 1 := by
        rw [hdetD]; simp
      push_cast at h1
      rw [hd_mod2, h20] at h1
      simpa using h1
    have h2M_mod2 : ((2 * (M : ℤ) : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [h20, zero_mul]
    have h2Mw_mod2 : ((2 * (M : ℤ) * w : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [h20]; ring
    exact ⟨hd_mod2, h2M_mod2, h2Mw_mod2, hu_mod2⟩
  -- Commutator `C = D * A^(2^(a-1)) * D⁻¹ * A^(-2^(a-1))` satisfies `C ∈ ker χ` AND `C *
  -- A^(-3*2^(a-1)) ∈ Γ(2N) ≤ Γ(N)`!
  let e : ℕ := 2 ^ (a - 1)
  have h2e : 2 * e = 2 ^ a := by
    simp only [e]; rw [← pow_succ', Nat.sub_add_cancel ha_pos]
  let Ae : SL(2, ℤ) := matA ^ (e : ℤ)
  let C : SL(2, ℤ) := D * Ae * D⁻¹ * Ae⁻¹
  have hAe_mem : Ae ∈ CongruenceSubgroup.Gamma 2 :=
    (CongruenceSubgroup.Gamma 2).zpow_mem matA_mem_Gamma2 (e : ℤ)
  have hC_mem : C ∈ CongruenceSubgroup.Gamma 2 := by
    have h1 := (CongruenceSubgroup.Gamma 2).mul_mem hD_mem hAe_mem
    have h2 := (CongruenceSubgroup.Gamma 2).mul_mem h1 ((CongruenceSubgroup.Gamma 2).inv_mem hD_mem)
    exact (CongruenceSubgroup.Gamma 2).mul_mem h2 ((CongruenceSubgroup.Gamma 2).inv_mem hAe_mem)
  have hchi_C : chi ⟨C, hC_mem⟩ = 1 := by
    have hC_eq : (⟨C, hC_mem⟩ : CongruenceSubgroup.Gamma 2) =
        ⟨D, hD_mem⟩ * ⟨Ae, hAe_mem⟩ * ⟨D, hD_mem⟩⁻¹ * ⟨Ae, hAe_mem⟩⁻¹ := rfl
    rw [hC_eq, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hcomm : chi ⟨D, hD_mem⟩ * chi ⟨Ae, hAe_mem⟩ * (chi ⟨D, hD_mem⟩)⁻¹ * (chi ⟨Ae, hAe_mem⟩)⁻¹ =
        (chi ⟨D, hD_mem⟩ * (chi ⟨D, hD_mem⟩)⁻¹) * (chi ⟨Ae, hAe_mem⟩ * (chi ⟨Ae, hAe_mem⟩)⁻¹) := by
      ac_rfl
    rw [hcomm, mul_inv_cancel, mul_inv_cancel, mul_one]
  -- Compute `X := C * matA ^ (-(3 * e : ℤ))` and check `X ∈ Γ(2*N) ≤ Γ(N)`!
  let X : SL(2, ℤ) := C * matA ^ (-(3 * (e : ℤ)))
  have hAe_val : Ae.1 = !![1, (2 ^ a : ℤ); 0, 1] := by
    rw [show Ae = matA ^ (e : ℤ) from rfl, matA_zpow_val (e : ℤ)]
    have : 2 * (e : ℤ) = (2 ^ a : ℤ) := by exact_mod_cast h2e
    rw [this]
  have hDinv_val : D⁻¹.1 = !![u, -(2 * (M : ℤ)); -(2 * (M : ℤ) * w), d] := by
    have hinv : D⁻¹ = ⟨!![u, -(2 * (M : ℤ)); -(2 * (M : ℤ) * w), d], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]; linear_combination hdetD⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext i j
      change (D.1 * (!![u, -(2 * (M : ℤ)); -(2 * (M : ℤ) * w), d] : Matrix (Fin 2) (Fin 2) ℤ)) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hdetD
      · ring
      · ring
      · linear_combination hdetD
    rw [hinv]
  have hC_mod2N : ∀ i j : Fin 2,
      (C.1 i j : ZMod (2 * N)) = ((matA ^ (3 * (e : ℤ))).1 i j : ZMod (2 * N)) := by
    -- Show `(2 * N : ℤ) ∣ C.1 i j - (matA ^ (3*e)).1 i j` by showing BOTH `2^a ∣ ...` AND `M ∣
    -- ...`!
    have hdvd_2a : ∀ i j : Fin 2, ((2 ^ a : ℕ) : ℤ) ∣ C.1 i j - (matA ^ (3 * (e : ℤ))).1 i j := by
      have h2a_zero : ((2 ^ a : ℤ) : ZMod (2 ^ a)) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ a)
      have h1 : ∀ i j : Fin 2, (Ae.1 i j : ZMod (2 ^ a)) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j
        : ZMod (2 ^ a)) := by
        intro i j; rw [hAe_val]
        fin_cases i <;> fin_cases j <;> simp [h2a_zero]
      have hAe_mod : slMod (2 ^ a) Ae = 1 := by
        ext i j; rw [slMod_val]
        change (Ae.1 i j : ZMod (2 ^ a)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a))) i j
        rw [h1 i j]; fin_cases i <;> fin_cases j <;> simp
      have hA3e_mod : slMod (2 ^ a) (matA ^ (3 * (e : ℤ))) = 1 := by
        have h3 : matA ^ (3 * (e : ℤ)) = Ae ^ (3 : ℤ) := by
          simp only [Ae, ← zpow_mul]; congr 1; ring
        rw [h3, map_zpow, hAe_mod, one_zpow]
      have hC_mod : slMod (2 ^ a) C = 1 := by
        simp only [C, map_mul, map_inv, hAe_mod, mul_one, inv_one, mul_inv_cancel]
      intro i j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hc := congr_arg (fun Y : SL(2, ZMod (2 ^ a)) => Y.1 i j) (hC_mod.trans hA3e_mod.symm)
      simp only [slMod_val] at hc
      rw [hc, sub_self]
    have hdvd_M : ∀ i j : Fin 2, (M : ℤ) ∣ C.1 i j - (matA ^ (3 * (e : ℤ))).1 i j := by
      have h2u : (2 : ZMod M) * (u : ZMod M) = 1 := by
        have h1 : ((d * u - (2 * (M : ℤ)) * (2 * (M : ℤ) * w) : ℤ) : ZMod M) = 1 := by
          rw [hdetD]; simp
        push_cast [d] at h1
        simpa using h1
      have hD_M : ∀ i j : Fin 2, (D.1 i j : ZMod M) = (!![(2 : ZMod M), 0; 0, (u : ZMod M)]) i j :=
        by
        intro i j; fin_cases i <;> fin_cases j <;> simp [D, d]
      have hDinv_M : ∀ i j : Fin 2, (D⁻¹.1 i j : ZMod M) = (!![(u : ZMod M), 0; 0, (2
        : ZMod M)]) i j := by
        intro i j; rw [hDinv_val]; fin_cases i <;> fin_cases j <;> simp [d]
      have hAe_M : ∀ i j : Fin 2, (Ae.1 i j : ZMod M) = (!![(1 : ZMod M), ((2 ^ a : ℤ)
        : ZMod M); 0, 1]) i j := by
        intro i j; rw [hAe_val]; fin_cases i <;> fin_cases j <;> simp
      have hAeinv_M : ∀ i j : Fin 2, (Ae⁻¹.1 i j : ZMod M) = (!![(1 : ZMod M), -((2 ^ a : ℤ)
        : ZMod M); 0, 1]) i j := by
        have hinv : Ae⁻¹ = matA ^ (-(e : ℤ)) := by simp [Ae]
        intro i j; rw [hinv, matA_zpow_val (-(e : ℤ))]
        have : 2 * -(e : ℤ) = -(2 ^ a : ℤ) := by
          have h : 2 * (e : ℤ) = (2 ^ a : ℤ) := by exact_mod_cast h2e
          linarith
        rw [this]; fin_cases i <;> fin_cases j <;> simp
      have hA3e_M : ∀ i j : Fin 2, ((matA ^ (3 * (e : ℤ))).1 i j : ZMod M) =
          (!![(1 : ZMod M), 3 * ((2 ^ a : ℤ) : ZMod M); 0, 1]) i j := by
        intro i j; rw [matA_zpow_val (3 * (e : ℤ))]
        have : 2 * (3 * (e : ℤ)) = 3 * (2 ^ a : ℤ) := by
          have h : 2 * (e : ℤ) = (2 ^ a : ℤ) := by exact_mod_cast h2e
          linarith
        rw [this]; fin_cases i <;> fin_cases j <;> simp
      have hC_M : slMod M C = slMod M (matA ^ (3 * (e : ℤ))) := by
        ext i j
        simp only [C, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two,
          slMod_val, hD_M, hDinv_M, hAe_M, hAeinv_M, hA3e_M]
        fin_cases i <;> fin_cases j <;> simp <;>
          (first | linear_combination h2u
                 | linear_combination -((2 : ZMod M) ^ a) * h2u
                 | ring)
      intro i j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hc := congr_arg (fun Y : SL(2, ZMod M) => Y.1 i j) hC_M
      simp only [slMod_val] at hc
      rw [hc, sub_self]
    intro i j
    have hcop_2a_M : Nat.Coprime (2 ^ a) M := by
      exact (Nat.coprime_two_left.mpr hM_odd).pow_left a
    have hcop_int : IsCoprime (((2 ^ a : ℕ) : ℤ)) (M : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_2a_M)
    have hdvd_2N : ((2 * N : ℕ) : ℤ) ∣ C.1 i j - (matA ^ (3 * (e : ℤ))).1 i j := by
      rw [← h2N_eq, Nat.cast_mul]
      exact hcop_int.mul_dvd (hdvd_2a i j) (hdvd_M i j)
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * N)).mpr hdvd_2N
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  have hX_mem_2N : X ∈ CongruenceSubgroup.Gamma (2 * N) := by
    rw [CongruenceSubgroup.Gamma_mem']
    have hCeq : slMod (2 * N) C = slMod (2 * N) (matA ^ (3 * (e : ℤ))) := by
      ext i j
      simp only [slMod_val, hC_mod2N]
    change slMod (2 * N) (C * matA ^ (-(3 * (e : ℤ)))) = 1
    rw [map_mul, hCeq, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one]
  have hX_mem_N : X ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem] at hX_mem_2N ⊢
    have hdvdN : N ∣ 2 * N := ⟨2, by ring⟩
    have hcast : ∀ t : ℤ, (t : ZMod (2 * N)) = 0 → (t : ZMod N) = 0 := fun t ht => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ht ⊢
      exact dvd_trans (Int.ofNat_dvd.mpr hdvdN) ht
    have hcast1 : ∀ t : ℤ, (t : ZMod (2 * N)) = 1 → (t : ZMod N) = 1 := fun t ht => by
      have h0 : ((t - 1 : ℤ) : ZMod (2 * N)) = 0 := by push_cast; rw [ht]; ring
      have h1 := hcast (t - 1) h0
      push_cast at h1; exact sub_eq_zero.mp h1
    exact ⟨hcast1 _ hX_mem_2N.1, hcast _ hX_mem_2N.2.1, hcast _ hX_mem_2N.2.2.1,
      hcast1 _ hX_mem_2N.2.2.2⟩
  have hX_nc : X ∈ gammaNC := hN_le hX_mem_N
  obtain ⟨hX_G2, hchi_X⟩ := mem_gammaNC_iff.mp hX_nc
  have hA3e_mem : matA ^ (3 * (e : ℤ)) ∈ CongruenceSubgroup.Gamma 2 :=
    (CongruenceSubgroup.Gamma 2).zpow_mem matA_mem_Gamma2 _
  have hchi_A3e : chi ⟨matA ^ (3 * (e : ℤ)), hA3e_mem⟩ = 1 := by
    have hCX : (⟨C, hC_mem⟩ : CongruenceSubgroup.Gamma 2) =
        ⟨X, hX_G2⟩ * ⟨matA ^ (3 * (e : ℤ)), hA3e_mem⟩ := by
      ext i j; simp [X, mul_assoc]
    have h1 := congr_arg chi hCX
    rw [map_mul, hchi_C, hchi_X, one_mul] at h1
    exact h1.symm
  have hz5_pow : zeta5 ^ (3 * e) = 1 := by
    have h1 : (⟨matA ^ (3 * (e : ℤ)), hA3e_mem⟩ : CongruenceSubgroup.Gamma 2) =
        (⟨matA, matA_mem_Gamma2⟩ : CongruenceSubgroup.Gamma 2) ^ (3 * e) := by
      apply Subtype.ext
      change matA ^ (3 * (e : ℤ)) = matA ^ (3 * e)
      rw [← zpow_natCast]
      congr 1
    rw [h1, map_pow] at hchi_A3e
    have h2 := congr_arg (fun u : ℂˣ => (u : ℂ)) hchi_A3e
    simpa [chi_matA] using h2
  have hdvd5 : 5 ∣ 3 * e := (zeta5_pow_eq_one_iff (3 * e)).mp hz5_pow
  have hcop5 : Nat.Coprime 5 (3 * e) := by
    refine Nat.Coprime.mul_right (by decide) ?_
    exact (show Nat.Coprime 5 2 by decide).pow_right (a - 1)
  have h51 : 5 ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl 5) hdvd5
    rwa [hcop5.gcd_eq_one] at this
  omega

/-- The 6 explicit right-coset representatives of `Γ(2)` in `SL(2, ℤ)`. -/
def rep6List : List SL(2, ℤ) :=
  [1, ModularGroup.T, ModularGroup.S,
    ModularGroup.S * ModularGroup.T,
    ModularGroup.T * ModularGroup.S,
    ModularGroup.S * ModularGroup.T * ModularGroup.S]

lemma slMod2_mem_rep6 (Y : SL(2, ZMod 2)) : Y ∈ rep6List.map (slMod 2) := by
  have hcard : (rep6List.map (slMod 2)).toFinset.card = Fintype.card (SL(2, ZMod 2)) := by
    decide
  have htop : (rep6List.map (slMod 2)).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : Y ∈ (rep6List.map (slMod 2)).toFinset := by rw [htop]; exact Finset.mem_univ Y
  exact List.mem_toFinset.mp hmem

lemma slmod2_surjective : Function.Surjective (slMod 2) := by
  intro Y
  rcases List.mem_map.mp (slMod2_mem_rep6 Y) with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

lemma exists_rep6 (σ : SL(2, ℤ)) :
    ∃ r ∈ rep6List, σ * r⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
  rcases List.mem_map.mp (slMod2_mem_rep6 (slMod 2 σ)) with ⟨r, hr, h⟩
  refine ⟨r, hr, ?_⟩
  rw [CongruenceSubgroup.Gamma_mem']
  change slMod 2 (σ * r⁻¹) = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

lemma gamma2_index : (CongruenceSubgroup.Gamma 2).index = 6 := by
  have hker : CongruenceSubgroup.Gamma 2 = (slMod 2).ker := rfl
  rw [hker, Subgroup.index_ker]
  have hrange : (slMod 2).range = ⊤ :=
    MonoidHom.range_eq_top.mpr slmod2_surjective
  rw [hrange, Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

lemma chi_range_card : Nat.card chi.range = 5 := by
  let ζu : ℂˣ := Units.mk0 zeta5 (Complex.exp_ne_zero _)
  have hζu_mem : ζu ∈ chi.range := ⟨⟨matA, matA_mem_Gamma2⟩, by ext; exact chi_matA⟩
  -- Every element of `chi.range` is a 5th root of unity, hence one of `ζu ^ j` for `j : Fin 5`.
  have hsub : ∀ x : chi.range, ∃ j : Fin 5, x.1 = ζu ^ j.1 := by
    intro ⟨x, hx⟩
    obtain ⟨γ, rfl⟩ := hx
    have h5 : (chi γ : ℂ) ^ 5 = 1 := chi_pow_five γ
    -- Since `∏ j : Fin 5, (X - C (zeta5 ^ j.1))` divides `X ^ 5 - 1` and both are monic deg 5,
    -- they are equal, so every root of `X ^ 5 - 1` is `zeta5 ^ j.1`!
    have hinj : Function.Injective (fun j : Fin 5 => zeta5 ^ j.1) := by
      intro i j hij
      dsimp only at hij
      rcases le_total i.1 j.1 with hle | hle
      · have h1 : zeta5 ^ (j.1 - i.1) = 1 := by
          have : zeta5 ^ i.1 * zeta5 ^ (j.1 - i.1) = zeta5 ^ i.1 * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, ← hij, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
        have hdvd := (zeta5_pow_eq_one_iff (j.1 - i.1)).mp h1
        have : j.1 - i.1 = 0 := by omega
        ext; omega
      · have h1 : zeta5 ^ (i.1 - j.1) = 1 := by
          have : zeta5 ^ j.1 * zeta5 ^ (i.1 - j.1) = zeta5 ^ j.1 * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, hij, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
        have hdvd := (zeta5_pow_eq_one_iff (i.1 - j.1)).mp h1
        have : i.1 - j.1 = 0 := by omega
        ext; omega
    let S5 : Finset ℂ := Finset.univ.image (fun j : Fin 5 => zeta5 ^ j.1)
    have hS5_card : S5.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hP_ne : (Polynomial.X ^ 5 - 1 : Polynomial ℂ) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ℂ) (by norm_num)).ne_zero
    have hroots : S5 ⊆ (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        ← pow_mul, mul_comm, pow_mul, (zeta5_pow_eq_one_iff 5).mpr (dvd_refl 5), one_pow, sub_self]
    have hcard_le : (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.toFinset.card ≤ 5 := by
      calc (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.toFinset.card
          ≤ (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ 5 - 1 : Polynomial ℂ).natDegree := Polynomial.card_roots' _
        _ = 5 := Polynomial.natDegree_X_pow_sub_C
    have hS5_eq : S5 = (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hroots (by rw [hS5_card]; exact hcard_le)
    have hmem_roots : (chi γ : ℂ) ∈ (Polynomial.X ^ 5 - 1 : Polynomial ℂ).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h5,
          sub_self]
    rw [← hS5_eq] at hmem_roots
    rcases Finset.mem_image.mp hmem_roots with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    ext; exact hj.symm
  let e : Fin 5 ≃ chi.range :=
    Equiv.ofBijective (fun j : Fin 5 => ⟨ζu ^ j.1, chi.range.pow_mem hζu_mem j.1⟩) (by
      constructor
      · intro i j hij
        have hc : zeta5 ^ i.1 = zeta5 ^ j.1 := by
          have := congr_arg (fun x : chi.range => (x.1 : ℂ)) hij
          change ((ζu ^ i.1 : ℂˣ) : ℂ) = ((ζu ^ j.1 : ℂˣ) : ℂ) at this
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
          exact this
        rcases le_total i.1 j.1 with hle | hle
        · have h1 : zeta5 ^ (j.1 - i.1) = 1 := by
            have : zeta5 ^ i.1 * zeta5 ^ (j.1 - i.1) = zeta5 ^ i.1 * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, ← hc, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
          have := (zeta5_pow_eq_one_iff (j.1 - i.1)).mp h1
          ext; omega
        · have h1 : zeta5 ^ (i.1 - j.1) = 1 := by
            have : zeta5 ^ j.1 * zeta5 ^ (i.1 - j.1) = zeta5 ^ j.1 * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, hc, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
          have := (zeta5_pow_eq_one_iff (i.1 - j.1)).mp h1
          ext; omega
      · intro x
        obtain ⟨j, hj⟩ := hsub x
        exact ⟨j, Subtype.ext hj.symm⟩)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma gammaNC_index : gammaNC.index = 30 := by
  have hrel : gammaNC.relIndex (CongruenceSubgroup.Gamma 2) = 5 := by
    have hsub : gammaNC.subgroupOf (CongruenceSubgroup.Gamma 2) = chi.ker := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_subgroupOf, mem_gammaNC_iff, MonoidHom.mem_ker]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
    rw [Subgroup.relIndex, hsub, Subgroup.index_ker, chi_range_card]
  rw [← Subgroup.relIndex_mul_index gammaNC_le_Gamma2, hrel, gamma2_index]

lemma gammaNC_finiteIndex : gammaNC.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (by rw [gammaNC_index]; norm_num)

/-! ### Section 5: The 6 conjugates of `lam`, integrality over `ℚ[j]`, primitivity, and cusps -/

lemma hFunc_add_one {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    hFunc (z + 1) = Complex.exp (Real.pi * Complex.I / 8) *
      (ModularForm.eta (2 * z) / ModularForm.eta (z / 2)) := by
  simp only [hFunc]
  have h2z : 2 * (z + 1) = 2 * z + ((2 : ℤ) : ℂ) := by push_cast; ring
  have hz1 : z + 1 = z + ((1 : ℤ) : ℂ) := by push_cast; ring
  rw [eta_half_add_half hz, h2z, hz1, eta_add_int (mem_uhp_two_mul hz) 2, eta_add_int hz 1]
  have hne_z := ModularForm.eta_ne_zero hz
  have hne_z2 := ModularForm.eta_ne_zero (mem_uhp_div_two hz)
  have hne_2z := ModularForm.eta_ne_zero (mem_uhp_two_mul hz)
  have hexp : (Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 24)) ^ 2 *
      Complex.exp (Real.pi * Complex.I / 24) /
      (Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24)) ^ 3 =
      Complex.exp (Real.pi * Complex.I / 8) := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1; push_cast; ring
  rw [← hexp]
  have he1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne_z, hne_z2, hne_2z, he1]

lemma hTilde_add_one {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : hTilde (z + 1) = (hTilde z)⁻¹ := by
  simp only [hTilde]
  have h2z : 2 * (z + 1) = 2 * z + ((2 : ℤ) : ℂ) := by push_cast; ring
  have hz1 : z + 1 = z + ((1 : ℤ) : ℂ) := by push_cast; ring
  rw [eta_half_add_half hz, h2z, hz1, eta_add_int (mem_uhp_two_mul hz) 2, eta_add_int hz 1]
  have hne_z := ModularForm.eta_ne_zero hz
  have hne_z2 := ModularForm.eta_ne_zero (mem_uhp_div_two hz)
  have hne_2z := ModularForm.eta_ne_zero (mem_uhp_two_mul hz)
  have hexp : Complex.exp (Real.pi * Complex.I / 24) ^ 2 *
      Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 24) /
      Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) ^ 3 = 1 := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
    have : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 24) +
        2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 24 -
        ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have he1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  calc (Complex.exp (Real.pi * Complex.I / 24) * ModularForm.eta z ^ 3 /
          (ModularForm.eta (z / 2) * ModularForm.eta (2 * z))) ^ 2 *
          (Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 24) * ModularForm.eta (2 * z)) /
          (Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) * ModularForm.eta z) ^ 3
      = (Complex.exp (Real.pi * Complex.I / 24) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 24) /
          Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 24) ^ 3) *
        (ModularForm.eta (z / 2) ^ 2 * ModularForm.eta (2 * z) / ModularForm.eta z ^ 3)⁻¹ := by
        field_simp [hne_z, hne_z2, hne_2z, he1]
    _ = (ModularForm.eta (z / 2) ^ 2 * ModularForm.eta (2 * z) / ModularForm.eta z ^ 3)⁻¹ := by
        rw [hexp, one_mul]

lemma lam_T_smul (z : ℍ) :
    lam (ModularGroup.T • z) = -16 * (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta ((z
      : ℂ) / 2)) ^ 8 := by
  have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  simp only [lam, hcoe, hFunc_add_one z.im_pos, mul_pow]
  have he8 : Complex.exp (Real.pi * Complex.I / 8) ^ 8 = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((8 : ℕ) : ℂ) * (Real.pi * Complex.I / 8) = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [he8]; ring

lemma lam_S_smul (z : ℍ) : lam (ModularGroup.S • z) = hTilde z ^ 8 := by
  have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]
  simp only [lam, hcoe]
  calc (16 : ℂ) * hFunc (-1 / (z : ℂ)) ^ 8
      = 16 * (hFunc (-1 / (z : ℂ)) ^ 2) ^ 4 := by ring
    _ = 16 * ((1 / 2 : ℂ) * hTilde z ^ 2) ^ 4 := by rw [hFunc_neg_one_div_sq z.im_pos]
    _ = hTilde z ^ 8 := by ring

lemma lam_ST_smul (z : ℍ)
  : lam ((ModularGroup.S * ModularGroup.T) • z) = (lam (ModularGroup.S • z))⁻¹ := by
  rw [mul_smul, lam_S_smul, lam_S_smul]
  have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  rw [hcoe, hTilde_add_one z.im_pos, inv_pow]

lemma lam_TS_smul (z : ℍ)
  : lam ((ModularGroup.T * ModularGroup.S) • z) = (lam (ModularGroup.T • z))⁻¹ := by
  rw [mul_smul, lam_T_smul, lam_T_smul]
  have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]
  rw [hcoe]
  have hz_ne : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have h2eq : 2 * (-1 / (z : ℂ)) = -1 / ((z : ℂ) / 2) := by field_simp [hz_ne]
  have hdeq : (-1 / (z : ℂ)) / 2 = -1 / (2 * (z : ℂ)) := by field_simp [hz_ne]
  have hη2 : ModularForm.eta (-1 / ((z : ℂ) / 2)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt ((z : ℂ) / 2) * ModularForm.eta ((z : ℂ) / 2)) :=
        by
    simpa [Function.comp_def] using ModularForm.eta_comp_eq_csqrt_I_inv (mem_uhp_div_two z.im_pos)
  have hη3 : ModularForm.eta (-1 / (2 * (z : ℂ))) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * (z : ℂ)) * ModularForm.eta (2 * (z : ℂ))) :=
        by
    simpa [Function.comp_def] using ModularForm.eta_comp_eq_csqrt_I_inv (mem_uhp_two_mul z.im_pos)
  have hne_sI : Complex.sqrt Complex.I ≠ 0 := csqrt_ne_zero Complex.I_ne_zero
  have hne_z2 := ModularForm.eta_ne_zero (mem_uhp_div_two z.im_pos)
  have hne_2z := ModularForm.eta_ne_zero (mem_uhp_two_mul z.im_pos)
  have hsq : (ModularForm.eta (2 * (-1 / (z : ℂ))) / ModularForm.eta ((-1 / (z : ℂ)) / 2)) ^ 2 =
      (1 / 4 : ℂ) * (ModularForm.eta ((z : ℂ) / 2) / ModularForm.eta (2 * (z : ℂ))) ^ 2 := by
    rw [h2eq, hdeq, hη2, hη3]
    have h1 : (Complex.sqrt ((z : ℂ) / 2)) ^ 2 = (z : ℂ) / 2 :=
      csqrt_sq (div_ne_zero hz_ne (by norm_num))
    have h2 : (Complex.sqrt (2 * (z : ℂ))) ^ 2 = 2 * (z : ℂ) :=
      csqrt_sq (mul_ne_zero (by norm_num) hz_ne)
    have hdiv : ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt ((z : ℂ) / 2) * ModularForm.eta ((z
      : ℂ) / 2)) /
        ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * (z : ℂ)) * ModularForm.eta (2 * (z
          : ℂ))))) ^ 2 =
        (Complex.sqrt ((z : ℂ) / 2) ^ 2 * ModularForm.eta ((z : ℂ) / 2) ^ 2) /
        (Complex.sqrt (2 * (z : ℂ)) ^ 2 * ModularForm.eta (2 * (z : ℂ)) ^ 2) := by
      rw [mul_div_mul_left _ _ (inv_ne_zero hne_sI)]; ring
    rw [hdiv, h1, h2]
    field_simp [hz_ne, hne_2z]; norm_num
  calc -16 * (ModularForm.eta (2 * (-1 / (z : ℂ))) / ModularForm.eta ((-1 / (z : ℂ)) / 2)) ^ 8
      = -16 * ((ModularForm.eta (2 * (-1 / (z : ℂ))) / ModularForm.eta ((-1 / (z
        : ℂ)) / 2)) ^ 2) ^ 4 := by ring
    _ = -16 * ((1 / 4 : ℂ) * (ModularForm.eta ((z : ℂ) / 2) / ModularForm.eta (2 * (z
      : ℂ))) ^ 2) ^ 4 := by rw [hsq]
    _ = (-16 * (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta ((z : ℂ) / 2)) ^ 8)⁻¹ := by
        field_simp [hne_z2, hne_2z]; ring

lemma lam_STS_smul (z : ℍ)
  : lam ((ModularGroup.S * ModularGroup.T * ModularGroup.S) • z) = (lam z)⁻¹ := by
  -- Use `S * T * S = (T⁻¹ * S) * T⁻¹ = (matA⁻¹ * T * S) * T⁻¹`!
  have hbraid : ModularGroup.S * ModularGroup.T * ModularGroup.S =
      matA⁻¹ * ((ModularGroup.T * ModularGroup.S) * ModularGroup.T⁻¹) := by
    have hTinv : ModularGroup.T⁻¹ = ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext i j
      change (ModularGroup.T.1 * (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    have hAinv : matA⁻¹ = matA ^ (-1 : ℤ) := by simp
    ext i j
    change ((ModularGroup.S.1 * ModularGroup.T.1) * ModularGroup.S.1) i j =
      (matA⁻¹.1 * ((ModularGroup.T.1 * ModularGroup.S.1) * ModularGroup.T⁻¹.1)) i j
    rw [hTinv, hAinv, matA_zpow_val (-1)]
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hbraid, mul_smul, lam_gamma2_invariant ((CongruenceSubgroup.Gamma 2).inv_mem matA_mem_Gamma2),
    mul_smul, lam_TS_smul, ← mul_smul, mul_inv_cancel, one_smul]

noncomputable def prodE (d : ℕ) (u : ℂ) : ℂ := ∏' n : ℕ, (1 - (u ^ d) ^ (n + 1))

lemma prodE_zero (d : ℕ) (hd : 0 < d) : prodE d 0 = 1 := by
  simp [prodE, zero_pow hd.ne']

lemma hasPowerSeriesIn_prodE (d : ℕ) (hd : 0 < d) :
    HasPowerSeriesIn (⊥ : Subring ℂ) (prodE d) := by
  have h1 := hasPowerSeriesIn_tprod_one_sub_pow 1
  have h2 := hasPowerSeriesIn_comp_smul_pow h1 (⊥ : Subring ℂ).one_mem hd
  refine h2.imp fun c hc => ?_
  rcases hc with ⟨r, hr, hcS, hsum⟩
  refine ⟨r, hr, hcS, fun q hq => ?_⟩
  simpa [prodE] using hsum q hq

lemma analyticAt_prodE (d : ℕ) (hd : 0 < d) : AnalyticAt ℂ (prodE d) 0 := by
  have h1 : AnalyticAt ℂ (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) ((0 : ℂ) ^ d) := by
    rw [zero_pow hd.ne']
    exact (ModularForm.differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)
  have h2 : AnalyticAt ℂ (fun u : ℂ => u ^ d) 0 := analyticAt_id.pow d
  exact AnalyticAt.comp (g := fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) (f :=
    fun u : ℂ => u ^ d) h1 h2

lemma eta_eq_qParam_prodE (z : ℍ) :
    ModularForm.eta (z : ℂ) = qParam 24 z * prodE 2 (qParam 2 z) ∧
    ModularForm.eta ((z : ℂ) / 2) = qParam 24 ((z : ℂ) / 2) * prodE 1 (qParam 2 z) ∧
    ModularForm.eta (2 * (z : ℂ)) = qParam 24 (2 * (z : ℂ)) * prodE 4 (qParam 2 z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ModularForm.eta, prodE]; congr 1; refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_pow]; congr 2
    simp only [qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · simp only [ModularForm.eta, prodE]; congr 1; refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_pow]; congr 2
    simp only [qParam, pow_one]; congr 1; push_cast; ring
  · simp only [ModularForm.eta, prodE]; congr 1; refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_pow]; congr 2
    simp only [qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma lam_eq_prodE (z : ℍ) :
    lam z = 16 * qParam 2 z * prodE 4 (qParam 2 z) ^ 16 * prodE 1 (qParam 2 z) ^ 8 /
      prodE 2 (qParam 2 z) ^ 24 := by
  obtain ⟨he2, he1, he4⟩ := eta_eq_qParam_prodE z
  simp only [lam, hFunc, he2, he1, he4]
  have hqpow : (qParam 24 (2 * (z : ℂ)) ^ 2 * qParam 24 ((z : ℂ) / 2) / qParam 24 (z : ℂ) ^ 3) ^ 8 =
    qParam 2 z := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hne : qParam 24 (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : prodE 2 (qParam 2 z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he2; exact ModularForm.eta_ne_zero z.im_pos he2
  calc (16 : ℂ) * ((qParam 24 (2 * (z : ℂ)) * prodE 4 (qParam 2 z)) ^ 2 *
          (qParam 24 ((z : ℂ) / 2) * prodE 1 (qParam 2 z)) /
          (qParam 24 (z : ℂ) * prodE 2 (qParam 2 z)) ^ 3) ^ 8
      = 16 * (qParam 24 (2 * (z : ℂ)) ^ 2 * qParam 24 ((z : ℂ) / 2) / qParam 24 (z : ℂ) ^ 3) ^ 8 *
          prodE 4 (qParam 2 z) ^ 16 * prodE 1 (qParam 2 z) ^ 8 / prodE 2 (qParam 2 z) ^ 24 := by
        field_simp [hne, hne2]
    _ = 16 * qParam 2 z * prodE 4 (qParam 2 z) ^ 16 * prodE 1 (qParam 2 z) ^ 8 /
      prodE 2 (qParam 2 z) ^ 24 := by
        rw [hqpow]

lemma lam_T_eq_prodE (z : ℍ) :
    lam (ModularGroup.T • z) =
      -16 * qParam 2 z * prodE 4 (qParam 2 z) ^ 8 / prodE 1 (qParam 2 z) ^ 8 := by
  obtain ⟨_, he1, he4⟩ := eta_eq_qParam_prodE z
  rw [lam_T_smul, he1, he4]
  have hqpow : (qParam 24 (2 * (z : ℂ)) / qParam 24 ((z : ℂ) / 2)) ^ 8 = qParam 2 z := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hne : qParam 24 ((z : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hne1 : prodE 1 (qParam 2 z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he1
    exact ModularForm.eta_ne_zero (mem_uhp_div_two z.im_pos) he1
  calc -16 * (qParam 24 (2 * (z : ℂ)) * prodE 4 (qParam 2 z) /
          (qParam 24 ((z : ℂ) / 2) * prodE 1 (qParam 2 z))) ^ 8
      = -16 * (qParam 24 (2 * (z : ℂ)) / qParam 24 ((z : ℂ) / 2)) ^ 8 *
          prodE 4 (qParam 2 z) ^ 8 / prodE 1 (qParam 2 z) ^ 8 := by
        field_simp [hne, hne1]
    _ = -16 * qParam 2 z * prodE 4 (qParam 2 z) ^ 8 / prodE 1 (qParam 2 z) ^ 8 := by
        rw [hqpow]

lemma lam_S_eq_prodE (z : ℍ) :
    lam (ModularGroup.S • z) =
      prodE 1 (qParam 2 z) ^ 16 * prodE 4 (qParam 2 z) ^ 8 / prodE 2 (qParam 2 z) ^ 24 := by
  obtain ⟨he2, he1, he4⟩ := eta_eq_qParam_prodE z
  rw [lam_S_smul]; simp only [hTilde, he2, he1, he4]
  have hqpow : (qParam 24 ((z : ℂ) / 2) ^ 2 * qParam 24 (2 * (z : ℂ)) / qParam 24 (z : ℂ) ^ 3) ^ 8 =
    1 := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
    have : ((8 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((z : ℂ) / 2) / (24 : ℝ)) +
        2 * Real.pi * Complex.I * (2 * (z : ℂ)) / (24 : ℝ) -
        ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (24 : ℝ))) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hne : qParam 24 (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : prodE 2 (qParam 2 z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he2; exact ModularForm.eta_ne_zero z.im_pos he2
  have h1 : (qParam 24 ((z : ℂ) /
    2) * prodE 1 (qParam 2 z)) ^ 2 * (qParam 24 (2 * (z : ℂ)) * prodE 4 (qParam 2 z)) /
      (qParam 24 (z : ℂ) * prodE 2 (qParam 2 z)) ^ 3 =
      (qParam 24 ((z : ℂ) / 2) ^ 2 * qParam 24 (2 * (z : ℂ)) / qParam 24 (z : ℂ) ^ 3) *
      (prodE 1 (qParam 2 z) ^ 2 * prodE 4 (qParam 2 z) / prodE 2 (qParam 2 z) ^ 3) := by
    field_simp [hne, hne2]
  rw [h1, mul_pow, hqpow, one_mul]; field_simp [hne2]

lemma lam_rep6_laurent :
    let QSub : Subring ℂ := (algebraMap ℚ ℂ).range
    ∀ r ∈ rep6List, ∃ H : ℂ → ℂ, HasPowerSeriesIn QSub H ∧
      ∀ z : ℍ, (qParam 2 z) * lam (r • z) = H (qParam 2 z) := by
  intro QSub r hr
  have hE1 : HasPowerSeriesIn QSub (prodE 1) :=
    hasPowerSeriesIn_mono bot_le (hasPowerSeriesIn_prodE 1 (by norm_num))
  have hE2 : HasPowerSeriesIn QSub (prodE 2) :=
    hasPowerSeriesIn_mono bot_le (hasPowerSeriesIn_prodE 2 (by norm_num))
  have hE4 : HasPowerSeriesIn QSub (prodE 4) :=
    hasPowerSeriesIn_mono bot_le (hasPowerSeriesIn_prodE 4 (by norm_num))
  have hA1 : AnalyticAt ℂ (prodE 1) 0 := analyticAt_prodE 1 (by norm_num)
  have hA2 : AnalyticAt ℂ (prodE 2) 0 := analyticAt_prodE 2 (by norm_num)
  have hA4 : AnalyticAt ℂ (prodE 4) 0 := analyticAt_prodE 4 (by norm_num)
  have h16Q : (16 : ℂ) ∈ QSub := ⟨16, by norm_num⟩
  have hm16Q : (-16 : ℂ) ∈ QSub := ⟨-16, by norm_num⟩
  have hinv16Q : ((16 : ℂ)⁻¹) ∈ QSub := ⟨(16 : ℚ)⁻¹, by norm_num⟩
  have hminv16Q : (-(16 : ℂ)⁻¹) ∈ QSub := ⟨-(16 : ℚ)⁻¹, by norm_num⟩
  simp only [rep6List, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `r = 1`
    refine ⟨fun u => 16 * u ^ 2 * prodE 4 u ^ 16 * prodE 1 u ^ 8 / prodE 2 u ^ 24, ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_div_of_eval_zero_eq_one
        (hasPowerSeriesIn_mul (hasPowerSeriesIn_mul (hasPowerSeriesIn_const_mul h16Q
          (hasPowerSeriesIn_pow hasPowerSeriesIn_id 2)) (hasPowerSeriesIn_pow hE4 16))
          (hasPowerSeriesIn_pow hE1 8))
        (hasPowerSeriesIn_pow hE2 24) (hA2.pow 24) (by simp [prodE_zero])
    · rw [one_smul, lam_eq_prodE]; ring
  · -- `r = T`
    refine ⟨fun u => -16 * u ^ 2 * prodE 4 u ^ 8 / prodE 1 u ^ 8, ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_div_of_eval_zero_eq_one
        (hasPowerSeriesIn_mul (hasPowerSeriesIn_const_mul hm16Q
          (hasPowerSeriesIn_pow hasPowerSeriesIn_id 2)) (hasPowerSeriesIn_pow hE4 8))
        (hasPowerSeriesIn_pow hE1 8) (hA1.pow 8) (by simp [prodE_zero])
    · rw [lam_T_eq_prodE]; ring
  · -- `r = S`
    refine ⟨fun u => u * (prodE 1 u ^ 16 * prodE 4 u ^ 8 / prodE 2 u ^ 24), ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_mul hasPowerSeriesIn_id
        (hasPowerSeriesIn_div_of_eval_zero_eq_one
          (hasPowerSeriesIn_mul (hasPowerSeriesIn_pow hE1 16) (hasPowerSeriesIn_pow hE4 8))
          (hasPowerSeriesIn_pow hE2 24) (hA2.pow 24) (by simp [prodE_zero]))
    · rw [lam_S_eq_prodE]
  · -- `r = S * T`
    refine ⟨fun u => u * (prodE 2 u ^ 24 / (prodE 1 u ^ 16 * prodE 4 u ^ 8)), ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_mul hasPowerSeriesIn_id
        (hasPowerSeriesIn_div_of_eval_zero_eq_one (hasPowerSeriesIn_pow hE2 24)
          (hasPowerSeriesIn_mul (hasPowerSeriesIn_pow hE1 16) (hasPowerSeriesIn_pow hE4 8))
          ((hA1.pow 16).mul (hA4.pow 8)) (by simp [prodE_zero]))
    · rw [lam_ST_smul, lam_S_eq_prodE, inv_div]
  · -- `r = T * S`
    refine ⟨fun u => -(16 : ℂ)⁻¹ * (prodE 1 u ^ 8 / prodE 4 u ^ 8), ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_const_mul hminv16Q
        (hasPowerSeriesIn_div_of_eval_zero_eq_one (hasPowerSeriesIn_pow hE1 8)
          (hasPowerSeriesIn_pow hE4 8) (hA4.pow 8) (by simp [prodE_zero]))
    · rw [lam_TS_smul, lam_T_eq_prodE]
      have hqne : qParam 2 z ≠ 0 := Complex.exp_ne_zero _
      obtain ⟨_, _, he4⟩ := eta_eq_qParam_prodE z
      have hne4 : prodE 4 (qParam 2 z) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at he4
        exact ModularForm.eta_ne_zero (mem_uhp_two_mul z.im_pos) he4
      field_simp [hqne, hne4]
  · -- `r = S * T * S`
    refine ⟨fun u => (16
      : ℂ)⁻¹ * (prodE 2 u ^ 24 / (prodE 4 u ^ 16 * prodE 1 u ^ 8)), ?_, fun z => ?_⟩
    · exact hasPowerSeriesIn_const_mul hinv16Q
        (hasPowerSeriesIn_div_of_eval_zero_eq_one (hasPowerSeriesIn_pow hE2 24)
          (hasPowerSeriesIn_mul (hasPowerSeriesIn_pow hE4 16) (hasPowerSeriesIn_pow hE1 8))
          ((hA4.pow 16).mul (hA1.pow 8)) (by simp [prodE_zero]))
    · rw [lam_STS_smul, lam_eq_prodE]
      have hqne : qParam 2 z ≠ 0 := Complex.exp_ne_zero _
      obtain ⟨_, he1, he4⟩ := eta_eq_qParam_prodE z
      have hne1 : prodE 1 (qParam 2 z) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at he1
        exact ModularForm.eta_ne_zero (mem_uhp_div_two z.im_pos) he1
      have hne4 : prodE 4 (qParam 2 z) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at he4
        exact ModularForm.eta_ne_zero (mem_uhp_two_mul z.im_pos) he4
      field_simp [hqne, hne1, hne4]

lemma rep6List_nodup_mod2 :
    (rep6List.map (slMod 2)).Nodup := by
  decide

noncomputable def rep6Fin : Finset SL(2, ℤ) := rep6List.toFinset

lemma rep6List_nodup : rep6List.Nodup :=
  List.Nodup.of_map _ rep6List_nodup_mod2

lemma rep6Fin_card : rep6Fin.card = 6 := by
  rw [rep6Fin, List.toFinset_card_of_nodup rep6List_nodup]; rfl

noncomputable def F6 (w : ℍ) : Polynomial ℂ :=
  ∏ r ∈ rep6Fin, (Polynomial.X - Polynomial.C (lam (r • w)))

lemma F6_sl2z_invariant (S : SL(2, ℤ)) (w : ℍ) : F6 (S • w) = F6 w := by
  have hperm : ∀ r ∈ rep6Fin, ∃ r' ∈ rep6Fin, (r * S) * r'⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
    intro r _
    obtain ⟨r', hr', hmem⟩ := exists_rep6 (r * S)
    exact ⟨r', List.mem_toFinset.mpr hr', hmem⟩
  let fS (r : SL(2, ℤ)) : SL(2, ℤ) := if hr : r ∈ rep6Fin then (hperm r hr).choose else r
  have hfS_mem : ∀ r ∈ rep6Fin, fS r ∈ rep6Fin := fun r hr => by
    dsimp only [fS]; rw [dif_pos hr]; exact (hperm r hr).choose_spec.1
  have hfS_G2 : ∀ r ∈ rep6Fin, (r * S) * (fS r)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := fun r hr => by
    dsimp only [fS]; rw [dif_pos hr]; exact (hperm r hr).choose_spec.2
  have hfS_mod : ∀ r ∈ rep6Fin, slMod 2 (fS r) = slMod 2 (r * S) := fun r hr => by
    have h1 := hfS_G2 r hr
    rw [CongruenceSubgroup.Gamma_mem'] at h1
    change slMod 2 ((r * S) * (fS r)⁻¹) = 1 at h1
    rw [map_mul, map_inv] at h1
    exact (eq_of_mul_inv_eq_one h1).symm
  have hmod_inj : Set.InjOn (slMod 2) rep6Fin := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : r₁ ∈ rep6List := List.mem_toFinset.mp (Finset.mem_coe.mp hr₁)
    have hr₂' : r₂ ∈ rep6List := List.mem_toFinset.mp (Finset.mem_coe.mp hr₂)
    have hnd := rep6List_nodup_mod2
    rw [List.nodup_map_iff_inj_on rep6List_nodup] at hnd
    exact hnd r₁ hr₁' r₂ hr₂' heq
  have hfS_inj : Set.InjOn fS rep6Fin := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : slMod 2 (r₁ * S) = slMod 2 (r₂ * S) := by
      rw [← hfS_mod r₁ hr₁, ← hfS_mod r₂ hr₂, heq]
    rw [map_mul, map_mul] at h1
    exact hmod_inj hr₁ hr₂ (mul_right_cancel h1)
  have hsurj : ∀ y ∈ rep6Fin, ∃ x, ∃ (_ : x ∈ rep6Fin), fS x = y := by
    have heq_set : Finset.image fS rep6Fin = rep6Fin :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hfS_mem)
        (le_of_eq (Finset.card_image_of_injOn hfS_inj).symm)
    intro y hy; rw [← heq_set] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  rw [F6, F6]
  refine Finset.prod_bij (fun r _ => fS r) hfS_mem (fun r₁ hr₁ r₂ hr₂ h => hfS_inj hr₁ hr₂ h)
    hsurj fun r hr => ?_
  have hlam : lam (r • (S • w)) = lam (fS r • w) := by
    rw [← mul_smul]
    have hmul : r * S = ((r * S) * (fS r)⁻¹) * fS r := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hmul, mul_smul, lam_gamma2_invariant (hfS_G2 r hr)]
  rw [hlam]

lemma F6_coeff_poly (k : ℕ) :
    ∃ P : Polynomial ℂ, (∀ m, P.coeff m ∈ (algebraMap ℚ ℂ).range) ∧
      ∀ w : ℍ, (F6 w).coeff k = P.eval (jInv w) := by
  let QSub : Subring ℂ := (algebraMap ℚ ℂ).range
  let Hr (r : SL(2, ℤ)) : ℂ → ℂ :=
    if hr : r ∈ rep6List then (lam_rep6_laurent r hr).choose else fun _ => 0
  have hHr_in : ∀ r ∈ rep6Fin, HasPowerSeriesIn QSub (Hr r) := by
    intro r hr
    have hr' : r ∈ rep6List := List.mem_toFinset.mp hr
    simp only [Hr, hr', ↓reduceDIte]
    exact (lam_rep6_laurent r hr').choose_spec.1
  have hHr_eq : ∀ r ∈ rep6Fin, ∀ w : ℍ, (qParam 2 w) * lam (r • w) = Hr r (qParam 2 w) := by
    intro r hr w
    have hr' : r ∈ rep6List := List.mem_toFinset.mp hr
    simp only [Hr, hr', ↓reduceDIte]
    exact (lam_rep6_laurent r hr').choose_spec.2 w
  refine exists_poly_in_j_of_sl2z_laurent (S := QSub) (M := 2) (K := 6) (by norm_num)
    (H := fun u : ℂ => (∏ r ∈ rep6Fin,
      (Polynomial.C u * Polynomial.X - Polynomial.C (Hr r u))).coeff k)
    (fun S w => by rw [F6_sl2z_invariant S w]) ?_ ?_ ?_
  · have h1 := mdifferentiable_coeff_prod_linear rep6Fin
      (A := fun _ _ => (1 : ℂ)) (B := fun r w => lam (r • w))
      (fun _ _ => mdifferentiable_const) (fun r _ =>
        lam_mdiff.comp (mdifferentiable_sl2z_smul r)) k
    have hfun : (fun w : ℍ => (F6 w).coeff k) =
        fun z : ℍ => (∏ r ∈ rep6Fin, (Polynomial.C (1 : ℂ) * Polynomial.X -
          Polynomial.C (lam (r • z)))).coeff k := by ext w; simp [F6]
    rw [hfun]; exact h1
  · exact hasPowerSeriesIn_coeff_prod_linear rep6Fin (A := fun _ u => u) (B := Hr)
      (fun _ _ => hasPowerSeriesIn_id) hHr_in k
  · intro w
    have hprod_eq : Polynomial.C ((qParam 2 w) ^ 6) * F6 w =
        ∏ r ∈ rep6Fin,
          (Polynomial.C (qParam 2 w) * Polynomial.X - Polynomial.C (Hr r (qParam 2 w))) := by
      simp only [F6]
      rw [show (qParam 2 w) ^ 6 = ∏ _r ∈ rep6Fin, qParam 2 w by simp [rep6Fin_card], map_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [mul_sub, ← map_mul, hHr_eq r hr w]
    have hc := congr_arg (fun p : Polynomial ℂ => p.coeff k) hprod_eq
    rw [Polynomial.coeff_C_mul] at hc
    exact hc

lemma exists_lam_poly_over_Q :
    ∃ P : Polynomial (Polynomial ℂ),
      P.Monic ∧ P.natDegree = 6 ∧
      (∀ k m : ℕ, (P.coeff k).coeff m ∈ (algebraMap ℚ ℂ).range) ∧
      VanishesOnJ P lam := by
  let QSub : Subring ℂ := (algebraMap ℚ ℂ).range
  let cPoly (k : ℕ) : Polynomial ℂ := (F6_coeff_poly k).choose
  let Plam : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ 6 + ∑ k ∈ Finset.range 6, Polynomial.C (cPoly k) * Polynomial.X ^ k
  have hPlam_deg : Plam.natDegree = 6 := by
    have hsum_deg : (∑ k ∈ Finset.range 6, Polynomial.C (cPoly k) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ 6 : Polynomial (Polynomial ℂ)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by decide : (⊥ : WithBot ℕ) < (6 : ℕ))]
      intro k hk
      have hk6 := Finset.mem_range.mp hk
      exact (Polynomial.degree_C_mul_X_pow_le k (cPoly k)).trans_lt (WithBot.coe_lt_coe.mpr hk6)
    rw [Polynomial.natDegree_eq_of_degree_eq_some]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_deg, Polynomial.degree_X_pow]
  have hPlam_monic : Plam.Monic := by
    have hsum_deg : (∑ k ∈ Finset.range 6, Polynomial.C (cPoly k) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ 6 : Polynomial (Polynomial ℂ)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by decide : (⊥ : WithBot ℕ) < (6 : ℕ))]
      intro k hk
      exact (Polynomial.degree_C_mul_X_pow_le k (cPoly k)).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    exact (Polynomial.monic_X_pow 6).add_of_left hsum_deg
  have hPlam_Q : ∀ k m : ℕ, (Plam.coeff k).coeff m ∈ QSub := by
    intro k m
    simp only [Plam, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine QSub.add_mem ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_one]; split_ifs; exacts [QSub.one_mem, QSub.zero_mem]
      · simp [QSub.zero_mem]
    · refine QSub.sum_mem fun i _ => ?_
      split_ifs
      · exact (F6_coeff_poly i).choose_spec.1 m
      · simp [QSub.zero_mem]
  have hPlam_eval : ∀ w : ℍ, evalX Plam (jInv w) = F6 w := by
    intro w
    have hF6_monic : (F6 w).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hF6_deg : (F6 w).natDegree = 6 := by
      rw [F6, Polynomial.natDegree_prod _ _ fun r _ =>
        (Polynomial.monic_X_sub_C (lam (r • w))).ne_zero]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, rep6Fin_card]
    ext k
    simp only [evalX, Plam, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < 6
    · have hk6 : k ≠ 6 := by omega
      simp only [hk6, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; exact ((F6_coeff_poly k).choose_spec.2 w).symm
      · intro b _ hbk; simp [hbk.symm]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · have hsum0 : (∑ x ∈ Finset.range 6, if k = x then cPoly x else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hlt := Finset.mem_range.mp hb
        have : k ≠ b := by omega
        simp [this]
      rw [hsum0, add_zero]
      by_cases hk6 : k = 6
      · subst hk6; simp only [↓reduceIte, Polynomial.eval_one]
        rw [← hF6_deg]; exact hF6_monic.leadingCoeff.symm
      · simp only [hk6, ↓reduceIte, Polynomial.eval_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨Plam, hPlam_monic, hPlam_deg, hPlam_Q, fun w => ?_⟩
  rw [hPlam_eval w]
  simp only [F6, Polynomial.eval_prod]
  have h1mem : (1 : SL(2, ℤ)) ∈ rep6Fin := List.mem_toFinset.mpr (by simp [rep6List])
  exact Finset.prod_eq_zero h1mem (by simp)

/-- Our explicit counterexample modular function `f(z) = (j(z) - 3457/2) * g(z)`. -/
noncomputable def fCounter (z : ℍ) : ℂ :=
  (jInv z - 3457 / 2) * gFunc z

lemma fCounter_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fCounter := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp jInv_mdiff).sub (differentiableOn_const _)).mul
    (UpperHalfPlane.mdifferentiable_iff.mp gFunc_mdiff)

lemma exists_fCounter_poly_deg30 :
    ∃ P : Polynomial (Polynomial ℂ),
      P.Monic ∧ HasAlgebraicCoeffs P ∧ VanishesOnJ P fCounter ∧ P.natDegree = 30 := by
  obtain ⟨Plam, hPlam_monic, hPlam_deg, hPlam_Q, hPlam_van⟩ := exists_lam_poly_over_Q
  let QSub : Subring ℂ := (algebraMap ℚ ℂ).range
  let shift : Polynomial ℂ := Polynomial.X - Polynomial.C (3457 / 2 : ℂ)
  -- `Pf(X, T) = T^30 + ∑_{k < 6} (c_k(X) / 16^(6-k)) * (X - 3457/2)^(30 - 5*k) * T^(5*k)`!
  let Pf : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ 30 +
      ∑ k ∈ Finset.range 6,
        Polynomial.C (Polynomial.C ((16 : ℂ)⁻¹ ^ (6 - k)) * Plam.coeff k * shift ^ (30 - 5 * k)) *
          Polynomial.X ^ (5 * k)
  have hsum_deg :
      (∑ k ∈ Finset.range 6,
        Polynomial.C (Polynomial.C ((16 : ℂ)⁻¹ ^ (6 - k)) * Plam.coeff k * shift ^ (30 - 5 * k)) *
          Polynomial.X ^ (5 * k)).degree < (Polynomial.X ^ 30 : Polynomial (Polynomial ℂ)).degree :=
            by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by decide : (⊥ : WithBot ℕ) < (30 : ℕ))]
    intro k hk
    have hk6 := Finset.mem_range.mp hk
    exact (Polynomial.degree_C_mul_X_pow_le (5 * k) _).trans_lt
      (WithBot.coe_lt_coe.mpr (show 5 * k < 30 by omega))
  have hPf_monic : Pf.Monic := (Polynomial.monic_X_pow 30).add_of_left hsum_deg
  have hPf_deg : Pf.natDegree = 30 := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_deg, Polynomial.degree_X_pow]
  have hpoly_Q_mul : ∀ {p q : Polynomial ℂ},
      (∀ m, p.coeff m ∈ QSub) → (∀ m, q.coeff m ∈ QSub) → ∀ m, (p * q).coeff m ∈ QSub := by
    intro p q hp hq m
    rw [Polynomial.coeff_mul]
    exact QSub.sum_mem fun x _ => QSub.mul_mem (hp x.1) (hq x.2)
  have hpoly_Q_pow : ∀ {p : Polynomial ℂ} (n : ℕ),
      (∀ m, p.coeff m ∈ QSub) → ∀ m, (p ^ n).coeff m ∈ QSub := by
    intro p n hp
    induction n with
    | zero =>
      intro m; rw [pow_zero, Polynomial.coeff_one]; split_ifs; exacts [QSub.one_mem, QSub.zero_mem]
    | succ n ih => intro m; rw [pow_succ]; exact hpoly_Q_mul ih hp m
  have hshift_Q : ∀ m : ℕ, shift.coeff m ∈ QSub := by
    intro m
    simp only [shift, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine QSub.sub_mem ?_ ?_
    · split_ifs; exacts [QSub.one_mem, QSub.zero_mem]
    · split_ifs; exacts [⟨3457 / 2, by norm_num⟩, QSub.zero_mem]
  have hPf_alg : HasAlgebraicCoeffs Pf := by
    intro n m
    suffices hmem : (Pf.coeff n).coeff m ∈ QSub by
      rcases hmem with ⟨q, hq⟩
      rw [← hq]
      exact isAlgebraic_algebraMap q
    simp only [Pf, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine QSub.add_mem ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_one]; split_ifs; exacts [QSub.one_mem, QSub.zero_mem]
      · simp [QSub.zero_mem]
    · refine QSub.sum_mem fun k _ => ?_
      split_ifs
      · refine hpoly_Q_mul (hpoly_Q_mul (fun r => ?_) (hPlam_Q k)) (hpoly_Q_pow _ hshift_Q) m
        rw [Polynomial.coeff_C]; split_ifs
        · exact QSub.pow_mem ⟨(16 : ℚ)⁻¹, by norm_num⟩ _
        · exact QSub.zero_mem
      · simp [QSub.zero_mem]
  have hPf_van : VanishesOnJ Pf fCounter := by
    intro z
    have hv := hPlam_van z
    rw [evalX, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
      Finset.sum_range_succ, ← Polynomial.leadingCoeff, hPlam_monic.leadingCoeff, hPlam_deg] at hv
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_one, one_mul] at hv
    -- `hv : (∑ k ∈ range 6, (Plam.coeff k).eval (jInv z) * lam z ^ k) + lam z ^ 6 = 0`!
    -- Multiply by `(jInv z - 3457/2)^30 / 16^6` and substitute `lam z = 16 * gFunc z ^ 5`!
    have hshift_eval : shift.eval (jInv z) = jInv z - 3457 / 2 := by simp [shift]
    have hterm : ∀ k ∈ Finset.range 6,
        ((16 : ℂ)⁻¹ ^ (6 - k) * (Plam.coeff k).eval (jInv z) * (jInv z - 3457 / 2) ^ (30 - 5 * k)) *
          fCounter z ^ (5 * k) =
        ((16 : ℂ)⁻¹ ^ 6 * (jInv z - 3457 / 2) ^ 30) *
          ((Plam.coeff k).eval (jInv z) * lam z ^ k) := by
      intro k hk
      have hk6 := Finset.mem_range.mp hk
      rw [fCounter, mul_pow, ← gFunc_pow_five z, mul_pow, ← pow_mul]
      have h1 : (jInv z - 3457 / 2) ^ (30 - 5 * k) * (jInv z - 3457 / 2) ^ (5 * k) =
          (jInv z - 3457 / 2) ^ 30 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : (16 : ℂ)⁻¹ ^ (6 - k) = (16 : ℂ)⁻¹ ^ 6 * (16 : ℂ) ^ k := by
        have : (16 : ℂ)⁻¹ ^ 6 = (16 : ℂ)⁻¹ ^ (6 - k) * (16 : ℂ)⁻¹ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
      rw [h2]
      calc (16 : ℂ)⁻¹ ^ 6 * 16 ^ k * (Plam.coeff k).eval (jInv z) *
              (jInv z - 3457 / 2) ^ (30 - 5 * k) *
              ((jInv z - 3457 / 2) ^ (5 * k) * gFunc z ^ (5 * k))
          = (16 : ℂ)⁻¹ ^ 6 * ((jInv z - 3457 / 2) ^ (30 - 5 * k) * (jInv z - 3457 / 2) ^ (5 * k)) *
              ((Plam.coeff k).eval (jInv z) * (16 ^ k * gFunc z ^ (5 * k))) := by ring
        _ = (16 : ℂ)⁻¹ ^ 6 * (jInv z - 3457 / 2) ^ 30 *
              ((Plam.coeff k).eval (jInv z) * (16 ^ k * gFunc z ^ (5 * k))) := by rw [h1]
    have hlead : fCounter z ^ 30 = ((16 : ℂ)⁻¹ ^ 6 * (jInv z - 3457 / 2) ^ 30) * lam z ^ 6 := by
      rw [fCounter, mul_pow, ← gFunc_pow_five z, mul_pow, ← pow_mul]
      have : (16 : ℂ)⁻¹ ^ 6 * (16 : ℂ) ^ 6 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc (jInv z - 3457 / 2) ^ 30 * gFunc z ^ 30
          = 1 * ((jInv z - 3457 / 2) ^ 30 * gFunc z ^ 30) := (one_mul _).symm
        _ = ((16 : ℂ)⁻¹ ^ 6 * 16 ^ 6) * ((jInv z - 3457 / 2) ^ 30 * gFunc z ^ 30) := by rw [this]
        _ = (16 : ℂ)⁻¹ ^ 6 * (jInv z - 3457 / 2) ^ 30 * (16 ^ 6 * gFunc z ^ (5 * 6)) := by ring
    simp only [evalX, Pf, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.coe_evalRingHom, hshift_eval]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hlead, ← mul_add, add_comm, hv, mul_zero]
  exact ⟨Pf, hPf_monic, hPf_alg, hPf_van, hPf_deg⟩

lemma lam_stabilizer_eq_Gamma2 (σ : SL(2, ℤ)) :
    (∀ z : ℍ, lam (σ • z) = lam z) ↔ σ ∈ CongruenceSubgroup.Gamma 2 := by
  constructor
  · intro hσ
    obtain ⟨r, hr, hG2⟩ := exists_rep6 σ
    have hr_fix : ∀ z : ℍ, lam (r • z) = lam z := by
      intro z
      have h1 : σ = (σ * r⁻¹) * r := by simp
      have h2 := hσ z
      rw [h1, mul_smul, lam_gamma2_invariant hG2] at h2
      exact h2
    have hq2_0 : Tendsto (fun t : ℝ => qParam 2 (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      have hpath : Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))
          atTop atImInfty := by
        rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpos : (0 : ℝ) < ((t : ℂ) * Complex.I).im := by simp [ht]
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
      exact (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 2)).comp hpath
    have hE_tend : ∀ d : ℕ, 0 < d →
        Tendsto (fun t : ℝ => prodE d (qParam 2 (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))))
          atTop (𝓝 1) := by
      intro d hd
      have h := (analyticAt_prodE d hd).continuousAt.tendsto.comp hq2_0
      rw [prodE_zero d hd] at h
      exact h
    have hlam_1 : Tendsto (fun t : ℝ =>
        lam (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ =>
          16 * qParam 2 (ofComplex ((t : ℂ) * Complex.I)) *
            prodE 4 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ^ 16 *
            prodE 1 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ^ 8 /
            prodE 2 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ^ 24) atTop (𝓝 0) := by
        have h := (((tendsto_const_nhds (x := (16 : ℂ)).mul hq2_0).mul
          ((hE_tend 4 (by norm_num)).pow 16)).mul
          ((hE_tend 1 (by norm_num)).pow 8)).div ((hE_tend 2 (by norm_num)).pow 24) (by norm_num)
        simp only [mul_zero, zero_mul, one_pow, div_one] at h
        exact h.congr fun _ => rfl
      exact h1.congr fun t => (lam_eq_prodE _).symm
    have hr1 : r = 1 := by
      simp only [rep6List, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · -- `r = T`: `lam (T • it) / (16 * u) → -1` while `lam (it) / (16 * u) → +1`!
        exfalso
        have hpos_lim : Tendsto (fun t : ℝ =>
            lam (ofComplex ((t : ℂ) * Complex.I)) /
              (16 * qParam 2 (ofComplex ((t : ℂ) * Complex.I))))
            atTop (𝓝 1) := by
          have h := (((hE_tend 4 (by norm_num)).pow 16).mul ((hE_tend 1 (by norm_num)).pow 8)).div
            ((hE_tend 2 (by norm_num)).pow 24) (by norm_num)
          simp only [one_pow, mul_one, div_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          rw [lam_eq_prodE]
          have hqne : qParam 2 (ofComplex ((t : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hqne]
        have hneg_lim : Tendsto (fun t : ℝ =>
            lam (ModularGroup.T • ofComplex ((t : ℂ) * Complex.I)) /
              (16 * qParam 2 (ofComplex ((t : ℂ) * Complex.I)))) atTop (𝓝 (-1)) := by
          have h := (((hE_tend 4 (by norm_num)).pow 8).div
            ((hE_tend 1 (by norm_num)).pow 8) (by norm_num)).neg
          simp only [one_pow, div_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          rw [lam_T_eq_prodE]
          have hqne : qParam 2 (ofComplex ((t : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hqne]
        have hneg_lim' := hneg_lim.congr fun t => by rw [hr_fix]
        have h1eq : (1 : ℂ) = -1 := tendsto_nhds_unique hpos_lim hneg_lim'
        norm_num at h1eq
      · -- `r = S`: `lam (S • it) → 1` while `lam (it) → 0`!
        exfalso
        have hS_lim : Tendsto (fun t : ℝ =>
            lam (ModularGroup.S • ofComplex ((t : ℂ) * Complex.I))) atTop (𝓝 1) := by
          have h := (((hE_tend 1 (by norm_num)).pow 16).mul ((hE_tend 4 (by norm_num)).pow 8)).div
            ((hE_tend 2 (by norm_num)).pow 24) (by norm_num)
          simp only [one_pow, mul_one, div_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          exact (lam_S_eq_prodE _).symm
        have h1eq : (1 : ℂ) = 0 := tendsto_nhds_unique (hS_lim.congr fun t => hr_fix _) hlam_1
        norm_num at h1eq
      · -- `r = S * T`: `lam (S*T • it) = (lam (S • it))⁻¹ → 1` while `lam (it) → 0`!
        exfalso
        have hST_lim : Tendsto (fun t : ℝ =>
            lam ((ModularGroup.S * ModularGroup.T) • ofComplex ((t : ℂ) * Complex.I)))
            atTop (𝓝 1) := by
          have h := ((hE_tend 2 (by norm_num)).pow 24).div
            (((hE_tend 1 (by norm_num)).pow 16).mul ((hE_tend 4 (by norm_num)).pow 8)) (by norm_num)
          simp only [one_pow, mul_one, div_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          rw [lam_ST_smul, lam_S_eq_prodE, inv_div]
        have h1eq : (1 : ℂ) = 0 := tendsto_nhds_unique (hST_lim.congr fun t => hr_fix _) hlam_1
        norm_num at h1eq
      · -- `r = T * S`: `u * lam (T*S • it) → -1/16` while `u * lam (it) → 0`!
        exfalso
        have hTS_lim : Tendsto (fun t : ℝ =>
            qParam 2 (ofComplex ((t : ℂ) * Complex.I)) *
              lam ((ModularGroup.T * ModularGroup.S) • ofComplex ((t : ℂ) * Complex.I)))
            atTop (𝓝 (-(16 : ℂ)⁻¹)) := by
          have h := (tendsto_const_nhds (x := -(16 : ℂ)⁻¹)).mul
            (((hE_tend 1 (by norm_num)).pow 8).div ((hE_tend 4 (by norm_num)).pow 8) (by norm_num))
          simp only [one_pow, div_one, mul_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          rw [lam_TS_smul, lam_T_eq_prodE]
          have hqne : qParam 2 (ofComplex ((t : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
          obtain ⟨_, _, he4⟩ := eta_eq_qParam_prodE (ofComplex ((t : ℂ) * Complex.I))
          have hne4 : prodE 4 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at he4
            exact ModularForm.eta_ne_zero (mem_uhp_two_mul (ofComplex ((t
              : ℂ) * Complex.I)).im_pos) he4
          field_simp [hqne, hne4]
        have h0_lim : Tendsto (fun t : ℝ =>
            qParam 2 (ofComplex ((t : ℂ) * Complex.I)) *
              lam (ofComplex ((t : ℂ) * Complex.I))) atTop (𝓝 0) := by
          simpa using hq2_0.mul hlam_1
        have h1eq : -(16 : ℂ)⁻¹ = 0 :=
          tendsto_nhds_unique (hTS_lim.congr fun t => by rw [hr_fix]) h0_lim
        norm_num at h1eq
      · -- `r = S * T * S`: `u * lam (S*T*S • it) → 1/16` while `u * lam (it) → 0`!
        exfalso
        have hSTS_lim : Tendsto (fun t : ℝ =>
            qParam 2 (ofComplex ((t : ℂ) * Complex.I)) *
              lam ((ModularGroup.S * ModularGroup.T * ModularGroup.S) •
                ofComplex ((t : ℂ) * Complex.I))) atTop (𝓝 ((16 : ℂ)⁻¹)) := by
          have h := (tendsto_const_nhds (x := (16 : ℂ)⁻¹)).mul
            (((hE_tend 2 (by norm_num)).pow 24).div
              (((hE_tend 4 (by norm_num)).pow 16).mul ((hE_tend 1 (by norm_num)).pow 8))
                (by norm_num))
          simp only [one_pow, mul_one, div_one] at h
          refine h.congr fun t => ?_
          dsimp only [Pi.div_apply]
          rw [lam_STS_smul, lam_eq_prodE]
          have hqne : qParam 2 (ofComplex ((t : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
          obtain ⟨_, he1, he4⟩ := eta_eq_qParam_prodE (ofComplex ((t : ℂ) * Complex.I))
          have hne1 : prodE 1 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at he1
            exact ModularForm.eta_ne_zero (mem_uhp_div_two (ofComplex ((t
              : ℂ) * Complex.I)).im_pos) he1
          have hne4 : prodE 4 (qParam 2 (ofComplex ((t : ℂ) * Complex.I))) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at he4
            exact ModularForm.eta_ne_zero (mem_uhp_two_mul (ofComplex ((t
              : ℂ) * Complex.I)).im_pos) he4
          field_simp [hqne, hne1, hne4]
        have h0_lim : Tendsto (fun t : ℝ =>
            qParam 2 (ofComplex ((t : ℂ) * Complex.I)) *
              lam (ofComplex ((t : ℂ) * Complex.I))) atTop (𝓝 0) := by
          simpa using hq2_0.mul hlam_1
        have h1eq : (16 : ℂ)⁻¹ = 0 :=
          tendsto_nhds_unique (hSTS_lim.congr fun t => by rw [hr_fix]) h0_lim
        norm_num at h1eq
    rw [hr1, inv_one, mul_one] at hG2
    exact hG2
  · exact fun h z => lam_gamma2_invariant h z

lemma fCounter_stabilizer_eq_gammaNC (σ : SL(2, ℤ)) :
    (∀ z : ℍ, fCounter (σ • z) = fCounter z) ↔ σ ∈ gammaNC := by
  constructor
  · intro hσ
    have hg_eq : ∀ z : ℍ, gFunc (σ • z) = gFunc z := by
      have hprod : ∀ z : ℍ, (jInv z - 3457 / 2) * (gFunc (σ • z) - gFunc z) = 0 := by
        intro z
        have h1 := hσ z
        simp only [fCounter, jInv_sl2z_invariant] at h1
        linear_combination h1
      have hA1 : AnalyticOnNhd ℂ (fun w => jInv (ofComplex w) - 3457 / 2) upperHalfPlaneSet :=
        ((UpperHalfPlane.mdifferentiable_iff.mp jInv_mdiff).sub (differentiableOn_const
          _)).analyticOnNhd
          UpperHalfPlane.isOpen_upperHalfPlaneSet
      have hA2 : AnalyticOnNhd ℂ (fun w =>
        gFunc (σ • ofComplex w) - gFunc (ofComplex w)) upperHalfPlaneSet := by
        have hgσ : MDiff (fun z : ℍ => gFunc (σ • z)) :=
          gFunc_mdiff.comp (mdifferentiable_sl2z_smul σ)
        exact ((UpperHalfPlane.mdifferentiable_iff.mp hgσ).sub
          (UpperHalfPlane.mdifferentiable_iff.mp gFunc_mdiff)).analyticOnNhd
          UpperHalfPlane.isOpen_upperHalfPlaneSet
      have hne1 : jInv (ofComplex Complex.I) - 3457 / 2 ≠ 0 := by
        have hI : ofComplex Complex.I = UpperHalfPlane.I :=
          UpperHalfPlane.ofComplex_apply_of_im_pos (z := Complex.I) (by simp)
        rw [hI, jInv_I]; norm_num
      have hev1 : ∀ᶠ w in 𝓝[≠] Complex.I, jInv (ofComplex w) - 3457 / 2 ≠ 0 :=
        eventually_ne_zero_nhdsNE_of_analytic hA1 (by simp [UpperHalfPlane.upperHalfPlaneSet])
          (by simp [UpperHalfPlane.upperHalfPlaneSet]) hne1
      have hev2 : ∀ᶠ w in 𝓝[≠] Complex.I, gFunc (σ • ofComplex w) - gFunc (ofComplex w) = 0 := by
        filter_upwards [hev1] with w hw
        exact (mul_eq_zero.mp (hprod (ofComplex w))).resolve_left hw
      have hzero : Set.EqOn (fun w =>
        gFunc (σ • ofComplex w) - gFunc (ofComplex w)) 0 upperHalfPlaneSet :=
        hA2.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_upperHalfPlaneSet
          (by simp [UpperHalfPlane.upperHalfPlaneSet]) hev2.frequently
      intro z
      have hz := hzero z.im_pos
      simp only [UpperHalfPlane.ofComplex_apply, Pi.zero_apply] at hz
      exact sub_eq_zero.mp hz
    have hlam : ∀ z : ℍ, lam (σ • z) = lam z := fun z => by
      rw [← gFunc_pow_five, ← gFunc_pow_five, hg_eq z]
    have hG2 : σ ∈ CongruenceSubgroup.Gamma 2 := (lam_stabilizer_eq_Gamma2 σ).mp hlam
    rw [mem_gammaNC_iff]
    refine ⟨hG2, ?_⟩
    ext
    have h1 := gFunc_gamma2_eq_chi ⟨σ, hG2⟩ UpperHalfPlane.I
    rw [hg_eq] at h1
    have h2 : ((chi ⟨σ, hG2⟩ : ℂ) - 1) * gFunc UpperHalfPlane.I = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (gFunc_ne_zero _))
  · intro hσ z
    obtain ⟨hG2, hchi⟩ := mem_gammaNC_iff.mp hσ
    simp only [fCounter, jInv_sl2z_invariant, gFunc_gamma2_eq_chi ⟨σ, hG2⟩, hchi, Units.val_one,
      one_mul]

lemma isMeromorphicAtCusps_fCounter : IsMeromorphicAtCusps fCounter := by
  intro σ
  refine ⟨2, ?_⟩
  -- `Δ(z)^2 * fCounter (σ • z) = (E₄(z)^3 - (3457/2)*Δ(z)) * (Δ(z) * gFunc (σ • z))`!
  have h1 : IsBoundedAtImInfty (fun z : ℍ => ModularForm.discriminant z * (jInv z - 3457 / 2)) := by
    have hE4 : IsBoundedAtImInfty (ModularForm.E₄ : ℍ → ℂ) :=
      ModularFormClass.bdd_at_infty ModularForm.E₄
    have hΔ : IsBoundedAtImInfty (ModularForm.discriminant : ℍ → ℂ) :=
      UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty ModularForm.discriminant_isZeroAtImInfty
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hE4 hΔ ⊢
    obtain ⟨M₁, A₁, hM₁⟩ := hE4
    obtain ⟨M₂, A₂, hM₂⟩ := hΔ
    refine ⟨max M₁ 0 ^ 3 + (3457 / 2 : ℝ) * max M₂ 0, max A₁ A₂, fun z hz => ?_⟩
    have hΔne := ModularForm.discriminant_ne_zero z
    have heq : ModularForm.discriminant z * (jInv z - 3457 / 2) =
        ModularForm.E₄ z ^ 3 - (3457 / 2 : ℂ) * ModularForm.discriminant z := by
      simp only [jInv]; field_simp [hΔne]
    rw [heq]
    have h1a : ‖ModularForm.E₄ z‖ ≤ max M₁ 0 :=
      le_trans (hM₁ z (le_trans (le_max_left _ _) hz)) (le_max_left _ _)
    have h2a : ‖ModularForm.discriminant z‖ ≤ max M₂ 0 :=
      le_trans (hM₂ z (le_trans (le_max_right _ _) hz)) (le_max_left _ _)
    calc ‖ModularForm.E₄ z ^ 3 - (3457 / 2 : ℂ) * ModularForm.discriminant z‖
        ≤ ‖ModularForm.E₄ z ^ 3‖ + ‖(3457 / 2 : ℂ) * ModularForm.discriminant z‖ := norm_sub_le _ _
      _ = ‖ModularForm.E₄ z‖ ^ 3 + (3457 / 2 : ℝ) * ‖ModularForm.discriminant z‖ := by
          rw [norm_pow, norm_mul, show ‖(3457 / 2 : ℂ)‖ = 3457 / 2 by norm_num]
      _ ≤ max M₁ 0 ^ 3 + (3457 / 2 : ℝ) * max M₂ 0 := by gcongr
  have h2 : IsBoundedAtImInfty (fun z : ℍ => ModularForm.discriminant z * gFunc (σ • z)) := by
    obtain ⟨r, hr, hG2⟩ := exists_rep6 σ
    obtain ⟨H, hHS, hHeq⟩ := lam_rep6_laurent r hr
    have hlam_eq : ∀ z : ℍ, lam (σ • z) = lam (r • z) := fun z => by
      rw [show σ = (σ * r⁻¹) * r by simp, mul_smul, lam_gamma2_invariant hG2]
    have hq_lam_bdd : IsBoundedAtImInfty (fun z : ℍ => qParam 2 z * lam (σ • z)) := by
      have hlim : Tendsto (fun z : ℍ => qParam 2 z * lam (σ • z)) atImInfty (𝓝 (H 0)) :=
        ((hasPowerSeriesIn_continuousAt hHS).tendsto.comp
          (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 2))).congr
          fun z => by dsimp only [Function.comp_def]; rw [hlam_eq z, hHeq z]
      exact isBoundedAtImInfty_of_tendsto hlim
    have hΔ_div_q : IsBoundedAtImInfty (fun z : ℍ => ModularForm.discriminant z / qParam 2 z) := by
      have hlim : Tendsto (fun z : ℍ => ModularForm.discriminant z / qParam 2 z) atImInfty (𝓝 0) :=
        by
        have hprod := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
        have hq2 := UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 2)
        have h := hq2.mul hprod
        rw [zero_mul] at h
        refine h.congr fun z => ?_
        have hΔ := ModularForm.discriminant_eq_q_prod z
        change ModularForm.discriminant z = qParam 1 z * ∏' n : ℕ, (1 - eta_q n z) ^ 24 at hΔ
        have hq12 : qParam 1 z = (qParam 2 z) ^ 2 := by
          simp only [qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hq2ne : qParam 2 z ≠ 0 := Complex.exp_ne_zero _
        rw [hΔ, hq12]; field_simp [hq2ne]
      exact isBoundedAtImInfty_of_tendsto hlim
    have hΔ0 := ModularForm.discriminant_isZeroAtImInfty
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hq_lam_bdd hΔ_div_q ⊢
    obtain ⟨B₁, A₁, hB₁⟩ := hq_lam_bdd
    obtain ⟨B₂, A₂, hB₂⟩ := hΔ_div_q
    have hΔ_le1 : ∃ A₃ : ℝ, ∀ z : ℍ, A₃ ≤ z.im → ‖ModularForm.discriminant z‖ ≤ 1 := by
      have hev := ((continuous_norm.tendsto (0 : ℂ)).comp hΔ0).eventually
        (Iio_mem_nhds (by rw [norm_zero]; exact zero_lt_one))
      rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
      obtain ⟨A₃, hA₃⟩ := hev
      exact ⟨A₃, fun z hz => (hA₃ z.im hz z rfl).le⟩
    obtain ⟨A₃, hA₃⟩ := hΔ_le1
    let B : ℝ := max (max B₁ 0 * max B₂ 0) 1
    refine ⟨B, max (max A₁ A₂) A₃, fun z hz => ?_⟩
    have hz1 : A₁ ≤ z.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have hz2 : A₂ ≤ z.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hz3 : A₃ ≤ z.im := le_trans (le_max_right _ _) hz
    have hΔlam : ‖ModularForm.discriminant z * lam (σ • z)‖ ≤ max B₁ 0 * max B₂ 0 := by
      have hqne : qParam 2 z ≠ 0 := Complex.exp_ne_zero _
      have heq : ModularForm.discriminant z * lam (σ • z) =
          (qParam 2 z * lam (σ • z)) * (ModularForm.discriminant z / qParam 2 z) := by
        field_simp [hqne]
      rw [heq, norm_mul]
      exact mul_le_mul (le_trans (hB₁ z hz1) (le_max_left _ _))
        (le_trans (hB₂ z hz2) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have hpow5 : ‖ModularForm.discriminant z * gFunc (σ • z)‖ ^ 5 ≤ B := by
      have h1 : ‖ModularForm.discriminant z * gFunc (σ • z)‖ ^ 5 =
          ‖ModularForm.discriminant z‖ ^ 4 * (‖ModularForm.discriminant z * lam (σ • z)‖ / 16) := by
        rw [← gFunc_pow_five (σ • z), norm_mul, norm_mul, norm_mul, norm_pow,
          show ‖(16 : ℂ)‖ = 16 by norm_num, mul_pow]; ring
      rw [h1]
      have hd4 : ‖ModularForm.discriminant z‖ ^ 4 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (hA₃ z hz3)
      have hl : ‖ModularForm.discriminant z * lam (σ • z)‖ / 16 ≤ max B₁ 0 * max B₂ 0 := by
        have := hΔlam; linarith [norm_nonneg (ModularForm.discriminant z * lam (σ • z))]
      calc ‖ModularForm.discriminant z‖ ^ 4 * (‖ModularForm.discriminant z * lam (σ • z)‖ / 16)
          ≤ 1 * (max B₁ 0 * max B₂ 0) :=
            mul_le_mul hd4 hl (by positivity) (by norm_num)
        _ = max B₁ 0 * max B₂ 0 := one_mul _
        _ ≤ B := le_max_left _ _
    have hB1 : 1 ≤ B := le_max_right _ _
    by_contra hgt
    push Not at hgt
    have hgt1 : 1 < ‖ModularForm.discriminant z * gFunc (σ • z)‖ := lt_of_le_of_lt hB1 hgt
    have h5 : B < ‖ModularForm.discriminant z * gFunc (σ • z)‖ ^ 5 := by
      calc B < ‖ModularForm.discriminant z * gFunc (σ • z)‖ := hgt
        _ = ‖ModularForm.discriminant z * gFunc (σ • z)‖ * 1 := (mul_one _).symm
        _ ≤ ‖ModularForm.discriminant z * gFunc (σ • z)‖ *
              ‖ModularForm.discriminant z * gFunc (σ • z)‖ ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hgt1.le) (norm_nonneg _)
        _ = ‖ModularForm.discriminant z * gFunc (σ • z)‖ ^ 5 := by ring
    linarith
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at h1 h2 ⊢
  obtain ⟨M₁, A₁, hM₁⟩ := h1
  obtain ⟨M₂, A₂, hM₂⟩ := h2
  refine ⟨max M₁ 0 * max M₂ 0, max A₁ A₂, fun z hz => ?_⟩
  have heq : ModularForm.discriminant z ^ 2 * fCounter (σ • z) =
      (ModularForm.discriminant z * (jInv z - 3457 / 2)) *
        (ModularForm.discriminant z * gFunc (σ • z)) := by
    simp only [fCounter, jInv_sl2z_invariant]; ring
  rw [heq, norm_mul]
  exact mul_le_mul (le_trans (hM₁ z (le_trans (le_max_left _ _) hz)) (le_max_left _ _))
    (le_trans (hM₂ z (le_trans (le_max_right _ _) hz)) (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

lemma fCounter_min_degree (Q : Polynomial (Polynomial ℂ)) (hQ : Q ≠ 0)
    (hvan : VanishesOnJ Q fCounter) : gammaNC.index ≤ Q.natDegree := by
  -- Construct 30 explicit elements `τ_i` in distinct right cosets of `gammaNC`!
  let reps30 : Fin 5 × Fin 6 → SL(2, ℤ) := fun p =>
    matA ^ (p.1.1 : ℕ) * (rep6List.get ⟨p.2.1, by simp [rep6List]⟩)
  have hdistinct : ∀ p q : Fin 5 × Fin 6, p ≠ q →
      ∃ z : ℍ, fCounter (reps30 p • z) ≠ fCounter (reps30 q • z) := by
    intro p q hpq
    by_contra hall
    push Not at hall
    have hfix : ∀ z : ℍ, fCounter ((reps30 p * (reps30 q)⁻¹) • z) = fCounter z := by
      intro z
      have := hall ((reps30 q)⁻¹ • z)
      simpa [mul_smul] using this
    have hmem : reps30 p * (reps30 q)⁻¹ ∈ gammaNC := (fCounter_stabilizer_eq_gammaNC _).mp hfix
    have hG2 : reps30 p * (reps30 q)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := gammaNC_le_Gamma2 hmem
    have hmod_p : slMod 2 (reps30 p) =
        slMod 2 (rep6List.get ⟨p.2.1, by simp [rep6List]⟩) := by
      simp only [reps30, map_mul, map_pow,
        CongruenceSubgroup.Gamma_mem'.mp matA_mem_Gamma2, one_pow, one_mul]
    have hmod_q : slMod 2 (reps30 q) =
        slMod 2 (rep6List.get ⟨q.2.1, by simp [rep6List]⟩) := by
      simp only [reps30, map_mul, map_pow,
        CongruenceSubgroup.Gamma_mem'.mp matA_mem_Gamma2, one_pow, one_mul]
    have hmod_eq : slMod 2 (rep6List.get ⟨p.2.1, by simp [rep6List]⟩) =
        slMod 2 (rep6List.get ⟨q.2.1, by simp [rep6List]⟩) := by
      rw [CongruenceSubgroup.Gamma_mem', map_mul, map_inv] at hG2
      change slMod 2 (reps30 p) * (slMod 2 (reps30 q))⁻¹ = 1 at hG2
      rw [hmod_p, hmod_q] at hG2
      exact eq_of_mul_inv_eq_one hG2
    have hp2q2 : p.2 = q.2 := by
      have hnd := rep6List_nodup_mod2
      rw [List.nodup_iff_injective_get] at hnd
      have hget : (rep6List.map (slMod 2)).get
          ⟨p.2.1, by simp [rep6List]⟩ =
          (rep6List.map (slMod 2)).get
          ⟨q.2.1, by simp [rep6List]⟩ := by
        simpa [List.get_eq_getElem] using hmod_eq
      have := hnd hget
      ext; exact congr_arg Fin.val this
    have hsimp : reps30 p * (reps30 q)⁻¹ = matA ^ (p.1.1 : ℤ) * matA ^ (-(q.1.1 : ℤ)) := by
      simp only [reps30, hp2q2, mul_inv_rev, ← mul_assoc, zpow_natCast]
      rw [mul_assoc (matA ^ p.1.1), mul_inv_cancel, mul_one, zpow_neg, zpow_natCast]
    rw [hsimp] at hmem
    obtain ⟨hG2', hchi1⟩ := mem_gammaNC_iff.mp hmem
    have hchi_eq : (chi ⟨matA ^ (p.1.1 : ℤ) * matA ^ (-(q.1.1 : ℤ)), hG2'⟩ : ℂ) = 1 := by
      rw [hchi1]; rfl
    have hchi_val : (chi ⟨matA ^ (p.1.1 : ℤ) * matA ^ (-(q.1.1 : ℤ)), hG2'⟩ : ℂ) =
        zeta5 ^ p.1.1 * (zeta5 ^ q.1.1)⁻¹ := by
      have hA1 : matA ^ (p.1.1 : ℤ) ∈ CongruenceSubgroup.Gamma 2 :=
        (CongruenceSubgroup.Gamma 2).zpow_mem matA_mem_Gamma2 _
      have hA2 : matA ^ (-(q.1.1 : ℤ)) ∈ CongruenceSubgroup.Gamma 2 :=
        (CongruenceSubgroup.Gamma 2).zpow_mem matA_mem_Gamma2 _
      have hmul : (⟨matA ^ (p.1.1 : ℤ) * matA ^ (-(q.1.1 : ℤ)),
          (CongruenceSubgroup.Gamma 2).mul_mem hA1 hA2⟩ : CongruenceSubgroup.Gamma 2) =
          (⟨matA, matA_mem_Gamma2⟩ : CongruenceSubgroup.Gamma 2) ^ p.1.1 *
          ((⟨matA, matA_mem_Gamma2⟩ : CongruenceSubgroup.Gamma 2) ^ q.1.1)⁻¹ := by
        ext i j; simp [zpow_natCast]
      rw [hmul, map_mul, map_inv, map_pow, map_pow]
      simp [chi_matA]
    rw [hchi_val] at hchi_eq
    have hz_eq : zeta5 ^ p.1.1 = zeta5 ^ q.1.1 :=
      eq_of_mul_inv_eq_one hchi_eq
    have hp1q1 : p.1 = q.1 := by
      rcases le_total p.1.1 q.1.1 with hle | hle
      · have h1 : zeta5 ^ (q.1.1 - p.1.1) = 1 := by
          have : zeta5 ^ p.1.1 * zeta5 ^ (q.1.1 - p.1.1) = zeta5 ^ p.1.1 * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, ← hz_eq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
        have := (zeta5_pow_eq_one_iff _).mp h1
        ext; omega
      · have h1 : zeta5 ^ (p.1.1 - q.1.1) = 1 := by
          have : zeta5 ^ q.1.1 * zeta5 ^ (p.1.1 - q.1.1) = zeta5 ^ q.1.1 * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, hz_eq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) this
        have := (zeta5_pow_eq_one_iff _).mp h1
        ext; omega
    exact hpq (Prod.ext hp1q1 hp2q2)
  -- Find `z₁ ∈ ℍ` where all 30 values `fCounter (reps30 p • z₁)` are pairwise distinct AND `evalX Q
  -- (jInv z₁) ≠ 0`!
  have hev_pair : ∀ p q : Fin 5 × Fin 6, p ≠ q →
      ∀ᶠ w in 𝓝[≠] Complex.I,
        fCounter (reps30 p • ofComplex w) ≠ fCounter (reps30 q • ofComplex w) := by
    intro p q hpq
    have hAp : AnalyticOnNhd ℂ (fun w => fCounter (reps30 p • ofComplex w)) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff.mp
        (fCounter_mdiff.comp (mdifferentiable_sl2z_smul (reps30 p)))).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hAq : AnalyticOnNhd ℂ (fun w => fCounter (reps30 q • ofComplex w)) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff.mp
        (fCounter_mdiff.comp (mdifferentiable_sl2z_smul (reps30 q)))).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    obtain ⟨z, hz⟩ := hdistinct p q hpq
    exact eventually_ne_nhdsNE_of_analytic hAp hAq (by simp [UpperHalfPlane.upperHalfPlaneSet])
      z.im_pos (by simpa [UpperHalfPlane.ofComplex_apply] using hz)
  have hev_Q : ∀ᶠ w in 𝓝[≠] Complex.I, evalX Q (jInv (ofComplex w)) ≠ 0 := by
    have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hA_lead : AnalyticOnNhd ℂ (fun w =>
      Q.leadingCoeff.eval (jInv (ofComplex w))) upperHalfPlaneSet := by
      have hm : DifferentiableOn ℂ (fun w =>
        Q.leadingCoeff.eval (jInv (ofComplex w))) upperHalfPlaneSet := by
        have hpoly : Differentiable ℂ (fun x : ℂ => Q.leadingCoeff.eval x) :=
          Polynomial.differentiable_aeval Q.leadingCoeff
        exact hpoly.comp_differentiableOn (UpperHalfPlane.mdifferentiable_iff.mp jInv_mdiff)
      exact hm.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
    -- `Q.leadingCoeff` is nonzero, and `jInv` takes infinitely many values (e.g. all `[1728, ∞)`),
    -- so `Q.leadingCoeff.eval (jInv z) ≠ 0` at some `z ∈ ℍ`!
    have hnot_zero : ∃ z : ℍ, Q.leadingCoeff.eval (jInv z) ≠ 0 := by
      -- Since `jInv (imPt t) → ∞` as `t → ∞`, pick `t` with `‖jInv (imPt t)‖` larger than all
      -- roots!
      have hroots : ∃ R : ℝ, 0 < R ∧ ∀ x : ℂ, R ≤ ‖x‖ → Q.leadingCoeff.eval x ≠ 0 := by
        let S := Q.leadingCoeff.roots.toFinset
        refine ⟨(∑ r ∈ S, ‖r‖) + 1, by positivity, fun x hx h0 => ?_⟩
        have hmem : x ∈ S := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hlead_ne, Polynomial.IsRoot]; exact h0
        have hle : ‖x‖ ≤ ∑ r ∈ S, ‖r‖ :=
          Finset.single_le_sum (fun r _ => norm_nonneg r) hmem
        linarith
      obtain ⟨R, hR, hRne⟩ := hroots
      have hΔ0 : Tendsto (fun t : ℝ => ‖ModularForm.discriminant
          (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))‖) atTop (𝓝 0) := by
        have h0 : Tendsto (ModularForm.discriminant : ℍ → ℂ) atImInfty (𝓝 0) :=
          ModularForm.discriminant_isZeroAtImInfty
        have hnorm : Tendsto (fun τ : ℍ => ‖ModularForm.discriminant τ‖) atImInfty (𝓝 0) := by
          have h1 := (continuous_norm.tendsto (0 : ℂ)).comp h0; rw [norm_zero] at h1; exact h1
        have hpath : Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))
            atTop atImInfty := by
          rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
          refine tendsto_id.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hpos : (0 : ℝ) < ((t : ℂ) * Complex.I).im := by simp [ht]
          simp [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
        exact hnorm.comp hpath
      have hev := (hΔ0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (R + 1) by positivity))).and
        (eventually_gt_atTop (0 : ℝ))
      obtain ⟨T, hTΔ, hTpos⟩ := hev.exists
      have hof : UpperHalfPlane.ofComplex ((T : ℂ) * Complex.I) = imPt T hTpos :=
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := (T : ℂ) * Complex.I) (by simp [hTpos])
      rw [hof] at hTΔ
      have hE := E4_imPt_real_and_ge_one T hTpos
      have hD := discriminant_imPt_real_and_pos T hTpos
      have hDnorm : (ModularForm.discriminant (imPt T hTpos)).re < 1 / (R + 1) := by
        have hDeq : ModularForm.discriminant (imPt T hTpos) =
            ((ModularForm.discriminant (imPt T hTpos)).re : ℂ) :=
          Complex.ext rfl (by simp [hD.1])
        rw [hDeq, Complex.norm_real, Real.norm_of_nonneg hD.2.le] at hTΔ
        exact hTΔ
      refine ⟨imPt T hTpos, hRne _ ?_⟩
      have hre : R ≤ (jInv (imPt T hTpos)).re := by
        rw [(jInv_imPt_real_and_div T hTpos).2, le_div_iff₀ hD.2]
        have hE3 : (1 : ℝ) ≤ (ModularForm.E₄ (imPt T hTpos)).re ^ 3 := one_le_pow₀ hE.2
        have hprod : R * (ModularForm.discriminant (imPt T hTpos)).re < R / (R + 1) := by
          calc R * (ModularForm.discriminant (imPt T hTpos)).re
              < R * (1 / (R + 1)) := mul_lt_mul_of_pos_left hDnorm hR
            _ = R / (R + 1) := by ring
        have hfrac : R / (R + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      exact le_trans hre (Complex.re_le_norm _)
    have hev_lead : ∀ᶠ w in 𝓝[≠] Complex.I, Q.leadingCoeff.eval (jInv (ofComplex w)) ≠ 0 := by
      obtain ⟨z, hz⟩ := hnot_zero
      exact eventually_ne_zero_nhdsNE_of_analytic hA_lead (by simp
        [UpperHalfPlane.upperHalfPlaneSet])
        z.im_pos (by simpa [UpperHalfPlane.ofComplex_apply] using hz)
    filter_upwards [hev_lead] with w hw hQ0
    have := congr_arg (fun p : Polynomial ℂ => p.coeff Q.natDegree) hQ0
    simp only [evalX, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.coeff_zero] at this
    exact hw this
  have hev_all : ∀ᶠ w in 𝓝[≠] Complex.I,
      w ∈ upperHalfPlaneSet ∧ evalX Q (jInv (ofComplex w)) ≠ 0 ∧
      ∀ p q : Fin 5 × Fin 6, p ≠ q →
        fCounter (reps30 p • ofComplex w) ≠ fCounter (reps30 q • ofComplex w) := by
    have hmem_I : ∀ᶠ w in 𝓝[≠] Complex.I, w ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (by simp [UpperHalfPlane.upperHalfPlaneSet]))
    have hfin_aux : ∀ (s : Finset ((Fin 5 × Fin 6) × (Fin 5 × Fin 6))),
        (∀ pq ∈ s, pq.1 ≠ pq.2) →
        ∀ᶠ w in 𝓝[≠] Complex.I, ∀ x ∈ s,
          fCounter (reps30 x.1 • ofComplex w) ≠ fCounter (reps30 x.2 • ofComplex w) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact Filter.Eventually.of_forall fun _ _ h =>
        (Finset.notMem_empty _ h).elim
      | insert a s _ ih =>
        intro hne
        have ha_ev := hev_pair a.1 a.2 (hne a (Finset.mem_insert_self a s))
        have hs_ev := ih fun pq hpq => hne pq (Finset.mem_insert_of_mem hpq)
        filter_upwards [ha_ev, hs_ev] with w hwa hws x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hwa
        · exact hws x hxs
    have hfin :=
      hfin_aux (Finset.univ.filter fun pq : (Fin 5 × Fin 6) × (Fin 5 × Fin 6) => pq.1 ≠ pq.2)
      fun pq hpq => (Finset.mem_filter.mp hpq).2
    filter_upwards [hmem_I, hev_Q, hfin] with w hw hQw hfw
    exact ⟨hw, hQw, fun p q hpq => hfw (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)⟩
  have hneBot : (𝓝[≠] Complex.I).NeBot := nhdsNE_neBot_complex Complex.I
  obtain ⟨w₁, hw₁, hQw₁, hdist₁⟩ := hev_all.exists
  let z₁ : ℍ := ⟨w₁, hw₁⟩
  have hof : ofComplex w₁ = z₁ := UpperHalfPlane.ofComplex_apply_of_im_pos hw₁
  rw [hof] at hQw₁ hdist₁
  let img30 : Finset ℂ := Finset.univ.image fun p : Fin 5 × Fin 6 => fCounter (reps30 p • z₁)
  have himg_card : img30.card = 30 := by
    have hinj : Function.Injective (fun p : Fin 5 × Fin 6 => fCounter (reps30 p • z₁)) := by
      intro p q hpq; by_contra hne; exact hdist₁ p q hne hpq
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have himg_sub : img30 ⊆ (evalX Q (jInv z₁)).roots.toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQw₁, Polynomial.IsRoot]
    have := hvan (reps30 p • z₁)
    rwa [jInv_sl2z_invariant] at this
  rw [gammaNC_index]
  calc 30 = img30.card := himg_card.symm
    _ ≤ (evalX Q (jInv z₁)).roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ (evalX Q (jInv z₁)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (evalX Q (jInv z₁)).natDegree := Polynomial.card_roots' _
    _ ≤ Q.natDegree := Polynomial.natDegree_map_le

lemma isPrimitiveModularFunction_fCounter : IsPrimitiveModularFunction gammaNC fCounter := by
  obtain ⟨Pf, hPf_monic, hPf_alg, hPf_van, hPf_deg⟩ := exists_fCounter_poly_deg30
  refine ⟨gammaNC_finiteIndex, fCounter_mdiff, fCounter_stabilizer_eq_gammaNC,
    isMeromorphicAtCusps_fCounter, ⟨Pf, hPf_monic, hPf_alg, hPf_van⟩,
    ⟨Pf, hPf_monic, hPf_alg, hPf_van, by rw [hPf_deg, gammaNC_index], fCounter_min_degree⟩⟩

/-! ### Section 6: Difference-quotient ramification lemma -/

lemma poly_eval_sub_eq_mul (p : Polynomial ℂ) (a b : ℂ) :
    p.eval a - p.eval b =
      (a - b) * ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
  have hpow : ∀ k : ℕ, a ^ k - b ^ k =
      (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hlast : (a - b) * (a ^ k * b ^ (k + 1 - 1 - k)) = a ^ (k + 1) - a ^ k * b := by
        simp [pow_succ]; ring
      have hshift : ∑ i ∈ Finset.range k, a ^ i * b ^ (k + 1 - 1 - i) =
          b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik := Finset.mem_range.mp hi
        have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hshift, show (a - b) * (b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) =
        b * ((a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) by ring, ← ih, hlast]
      ring
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, show (a - b) * (p.coeff k * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) =
    p.coeff k * ((a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) by ring, ← hpow k]

lemma poly_deriv_eval_eq_sum (p : Polynomial ℂ) (a : ℂ) :
    (Polynomial.derivative p).eval a =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∑ i ∈ Finset.range k, a ^ i * a ^ (k - 1 - i) := by
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, a ^ i * a ^ (k - 1 - i) = (k : ℂ) * a ^ (k - 1) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have : ∀ i ∈ Finset.range (k + 1), a ^ i * a ^ (k + 1 - 1 - i) = a ^ k := fun i hi => by
        have hik := Finset.mem_range.mp hi
        rw [← pow_add, show i + (k + 1 - 1 - i) = k by omega]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp
  simp_rw [h1]
  by_cases hp0 : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C, Polynomial.eval_zero,
      Polynomial.natDegree_C]
    simp
  · rw [Polynomial.eval_eq_sum_range' (n := p.natDegree) (by
      have := Polynomial.natDegree_derivative_le p; omega)]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Core 20-line ramification lemma: if two distinct holomorphic branches `u, v` both solve a
polynomial `Q` with holomorphic coefficients and coalesce at `z₀`, then `(∂Q/∂T)(z₀, u z₀) = 0`. -/
lemma repeated_root_of_holo_coalesce {Q : Polynomial (ℍ → ℂ)} {u v : ℍ → ℂ} {z₀ : ℍ}
    (hQ : ∀ k, MDiff (Q.coeff k)) (hu : MDiff u) (hv : MDiff v)
    (hneq : ∃ z₁ : ℍ, u z₁ ≠ v z₁) (hcoal : u z₀ = v z₀)
    (hu_root : ∀ z : ℍ, (evalAt Q z).eval (u z) = 0)
    (hv_root : ∀ z : ℍ, (evalAt Q z).eval (v z) = 0) :
    (Polynomial.derivative (evalAt Q z₀)).eval (u z₀) = 0 := by
  have hAu : AnalyticOnNhd ℂ (u ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp hu).analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hAv : AnalyticOnNhd ℂ (v ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp hv).analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hev_ne : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), u (ofComplex w) ≠ v (ofComplex w) := by
    obtain ⟨z₁, hz₁⟩ := hneq
    exact eventually_ne_nhdsNE_of_analytic hAu hAv z₀.im_pos z₁.im_pos
      (by simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hz₁)
  let D : ℕ := Q.natDegree
  let S (z : ℍ) : ℂ :=
    ∑ k ∈ Finset.range (D + 1),
      Q.coeff k z * ∑ i ∈ Finset.range k, u z ^ i * v z ^ (k - 1 - i)
  have hS_zero : ∀ z : ℍ, u z ≠ v z → S z = 0 := by
    intro z hne
    have hdeg_le : (evalAt Q z).natDegree ≤ D := Polynomial.natDegree_map_le
    have hsub := poly_eval_sub_eq_mul (evalAt Q z) (u z) (v z)
    rw [hu_root z, hv_root z, sub_self] at hsub
    have hsum_eq :
        (∑ k ∈ Finset.range ((evalAt Q z).natDegree + 1),
          (evalAt Q z).coeff k * ∑ i ∈ Finset.range k, u z ^ i * v z ^ (k - 1 - i)) = S z := by
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg_le 1)) ?_ |>.trans ?_
      · intro k _ hk
        have hgt : (evalAt Q z).natDegree < k := by
          rw [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [evalAt]
    rw [hsum_eq] at hsub
    exact (mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr hne)
  have hS_cont : ContinuousAt (S ∘ ofComplex) (z₀ : ℂ) := by
    have hdiff : DifferentiableOn ℂ (S ∘ ofComplex) upperHalfPlaneSet := by
      have hfun : S ∘ ofComplex = fun w : ℂ =>
          ∑ k ∈ Finset.range (D + 1),
            ((Q.coeff k ∘ ofComplex) w) *
              ∑ i ∈ Finset.range k, ((u ∘ ofComplex) w) ^ i * ((v ∘ ofComplex) w) ^ (k - 1 - i) :=
        funext fun _ => rfl
      rw [hfun]
      refine DifferentiableOn.fun_sum fun k _ => ?_
      refine (UpperHalfPlane.mdifferentiable_iff.mp (hQ k)).mul
        (DifferentiableOn.fun_sum fun i _ => ?_)
      exact ((UpperHalfPlane.mdifferentiable_iff.mp hu).pow i).mul
        ((UpperHalfPlane.mdifferentiable_iff.mp hv).pow _)
    exact (hdiff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
      z₀.im_pos)).continuousAt
  have hS_tend : Tendsto (S ∘ ofComplex) (𝓝[≠] (z₀ : ℂ)) (𝓝 (S z₀)) := by
    have h1 : Tendsto (S ∘ ofComplex) (𝓝[≠] (z₀ : ℂ)) (𝓝 ((S ∘ ofComplex) (z₀ : ℂ))) :=
      hS_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h1
  have hS_tend0 : Tendsto (S ∘ ofComplex) (𝓝[≠] (z₀ : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev_ne.mono fun w hw => (hS_zero (ofComplex w) hw).symm)
  have hneBot : (𝓝[≠] (z₀ : ℂ)).NeBot := nhdsNE_neBot_complex (z₀ : ℂ)
  have hSz0 : S z₀ = 0 := tendsto_nhds_unique hS_tend hS_tend0
  rw [poly_deriv_eval_eq_sum]
  have hdeg_le : (evalAt Q z₀).natDegree ≤ D := Polynomial.natDegree_map_le
  have hsum_eq :
      (∑ k ∈ Finset.range ((evalAt Q z₀).natDegree + 1),
        (evalAt Q z₀).coeff k * ∑ i ∈ Finset.range k, u z₀ ^ i * u z₀ ^ (k - 1 - i)) = S z₀ := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg_le 1)) ?_).trans ?_
    · intro k _ hk
      have hgt : (evalAt Q z₀).natDegree < k := by rw [Finset.mem_range] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [evalAt, hcoal]
  rw [hsum_eq, hSz0]

lemma not_separable_of_eval_and_deriv_zero {p : Polynomial ℂ} {a : ℂ}
    (hp : p.eval a = 0) (hp' : (Polynomial.derivative p).eval a = 0) : ¬ p.Separable := by
  intro hsep
  have hd1 : Polynomial.X - Polynomial.C a ∣ p := Polynomial.dvd_iff_isRoot.mpr hp
  have hd2 : Polynomial.X - Polynomial.C a ∣ Polynomial.derivative p :=
    Polynomial.dvd_iff_isRoot.mpr hp'
  have hunit : IsUnit (Polynomial.X - Polynomial.C a) := hsep.isUnit_of_dvd' hd1 hd2
  have hdeg0 : (Polynomial.X - Polynomial.C a).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hunit
  simp at hdeg0

/-- Lift `P : Polynomial (Polynomial ℂ)` to `Polynomial (ℍ → ℂ)` by evaluating `X` at `jInv`. -/
noncomputable def liftPolyJ (P : Polynomial (Polynomial ℂ)) : Polynomial (ℍ → ℂ) :=
  P.map {
    toFun := fun q z => q.eval (jInv z)
    map_one' := by ext z; simp
    map_mul' := fun p q => by ext z; simp
    map_zero' := by ext z; simp
    map_add' := fun p q => by ext z; simp
  }

lemma evalAt_liftPolyJ (P : Polynomial (Polynomial ℂ)) (z : ℍ) :
    evalAt (liftPolyJ P) z = evalX P (jInv z) := by
  ext k; simp [evalAt, liftPolyJ, evalX]

lemma mdiff_coeff_liftPolyJ (P : Polynomial (Polynomial ℂ)) (k : ℕ) :
    MDiff ((liftPolyJ P).coeff k) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hfun : ((liftPolyJ P).coeff k) ∘ ofComplex =
      fun w => (P.coeff k).eval (jInv (ofComplex w)) := by
    ext w; simp [liftPolyJ]
  rw [hfun]
  exact (Polynomial.differentiable_aeval (P.coeff k)).comp_differentiableOn
    (UpperHalfPlane.mdifferentiable_iff.mp jInv_mdiff)

/-! ### Section 7: Refutation of Questions 1, 2, 3 and final `OMA.disproof` -/

lemma not_question1_fCounter : ¬ Question1 fCounter := by
  rintro ⟨γ, P, _, _, hPvan, hPbranch⟩
  obtain ⟨w₀, hw₀⟩ := exists_jInv_eq_3457_div_2
  -- Clear denominators of `γ` to get `A ∈ M₂(ℤ)` with `det A = M > 0`.
  let d₀ : ℕ := (γ.1.1 0 0).den * (γ.1.1 0 1).den * (γ.1.1 1 0).den * (γ.1.1 1 1).den
  have hd₀_pos : 0 < d₀ := by
    have := (γ.1.1 0 0).pos; have := (γ.1.1 0 1).pos
    have := (γ.1.1 1 0).pos; have := (γ.1.1 1 1).pos; positivity
  have hmul_int : ∀ i j : Fin 2, ∃ n : ℤ, ((d₀ : ℚ) * γ.1.1 i j) = (n : ℚ) := by
    intro i j
    have hdvd : (γ.1.1 i j).den ∣ d₀ := by
      fin_cases i <;> fin_cases j <;> simp only [d₀]
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℤ) * (γ.1.1 i j).num, ?_⟩
    rw [hm]
    have hden_ne : ((γ.1.1 i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (γ.1.1 i j).pos.ne'
    have hrat := (Rat.num_div_den (γ.1.1 i j)).symm
    push_cast
    calc ((γ.1.1 i j).den : ℚ) * (m : ℚ) * γ.1.1 i j
        = ((γ.1.1 i j).den : ℚ) * (m : ℚ) * ((γ.1.1 i j).num / (γ.1.1 i j).den) := by rw [← hrat]
      _ = (m : ℚ) * (γ.1.1 i j).num := by field_simp [hden_ne]
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (hmul_int i j).choose
  have hA_rat : ∀ i j : Fin 2, (A i j : ℚ) = (d₀ : ℚ) * γ.1.1 i j :=
    fun i j => (hmul_int i j).choose_spec.symm
  have hA_det_pos : 0 < A.det := by
    have : (A.det : ℚ) = (d₀ : ℚ) ^ 2 * γ.1.det.val := by
      simp only [Matrix.det_fin_two, Matrix.GeneralLinearGroup.val_det_apply]
      push_cast; rw [hA_rat 0 0, hA_rat 1 1, hA_rat 0 1, hA_rat 1 0]; ring
    have : (0 : ℚ) < (A.det : ℚ) := by
      rw [this]; exact mul_pos (pow_pos (Nat.cast_pos.mpr hd₀_pos) 2) γ.2
    exact_mod_cast this
  set M : ℕ := A.det.toNat
  have hM_eq : (M : ℤ) = A.det := Int.toNat_of_nonneg hA_det_pos.le
  have hM_pos : 0 < M := by omega
  have hact_eq : ∀ z : ℍ, gl2QPosAct γ z = intMatToGLReal A hA_det_pos • z := by
    intro z
    have hdetQ : 0 < (gl2QToReal γ.1).det.val := by
      have h1 : (gl2QToReal γ.1).det.val = (γ.1.det.val : ℝ) := by
        change ((γ.1.1).map (Rat.castHom ℝ)).det = (γ.1.1.det : ℝ)
        simp [Matrix.det_fin_two]
      rw [h1]; exact_mod_cast γ.2
    ext
    rw [gl2QPosAct, UpperHalfPlane.coe_smul_of_det_pos hdetQ,
      UpperHalfPlane.coe_smul_of_det_pos (intMatToGLReal_det_pos A hA_det_pos)]
    have hA_real : ∀ i j : Fin 2,
        ((intMatToGLReal A hA_det_pos : GL (Fin 2) ℝ) i j : ℂ) =
          (d₀ : ℂ) * ((gl2QToReal γ.1 : GL (Fin 2) ℝ) i j : ℂ) := by
      intro i j
      have h1 : (A i j : ℝ) = (d₀ : ℝ) * (γ.1.1 i j : ℝ) := by exact_mod_cast hA_rat i j
      change ((A i j : ℝ) : ℂ) = (d₀ : ℂ) * ((γ.1.1 i j : ℝ) : ℂ)
      rw [h1]; push_cast; rfl
    have hd₀_c : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
    have hnum : UpperHalfPlane.num (intMatToGLReal A hA_det_pos) z =
        (d₀ : ℂ) * UpperHalfPlane.num (gl2QToReal γ.1) z := by
      simp only [UpperHalfPlane.num, hA_real]; ring
    have hden : UpperHalfPlane.denom (intMatToGLReal A hA_det_pos) z =
        (d₀ : ℂ) * UpperHalfPlane.denom (gl2QToReal γ.1) z := by
      simp only [UpperHalfPlane.denom, hA_real]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hd₀_c]
  -- Pick `z₀ = γ⁻¹ • w₀`, so `gl2QPosAct γ z₀ = w₀`, hence `¬ IsIntegral ℤ (jInv z₀)`!
  let z₀ : ℍ := (gl2QToReal γ.1)⁻¹ • w₀
  have hγz₀ : gl2QPosAct γ z₀ = w₀ := by
    simp only [gl2QPosAct, z₀, smul_inv_smul]
  have hnot_int : ¬ IsIntegral ℤ (jInv z₀) := by
    intro hint
    have h1 := isIntegral_jInv_gl2QPosAct (γ := γ) hint
    rw [hγz₀, hw₀] at h1
    exact not_isIntegral_3457_div_2 h1
  -- Since `gammaNC` is not congruence, pick `C ∈ Γ(M) \ gammaNC`, and form `τ = A⁻¹ C A ∈ SL(2,
  -- ℤ)`!
  have hnot_le : ¬ CongruenceSubgroup.Gamma M ≤ gammaNC := fun hle =>
    not_isCongruenceSubgroup_gammaNC ⟨M, hM_pos, hle⟩
  obtain ⟨C, hC_M, hC_not_nc⟩ := Set.not_subset.mp hnot_le
  -- Write `C = 1 + M • D` with `D : Matrix (Fin 2) (Fin 2) ℤ`!
  have hC_sub_dvd : ∀ i j : Fin 2, (M : ℤ) ∣ (C.1 - 1) i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hCm := CongruenceSubgroup.Gamma_mem'.mp hC_M
    have hc := congr_arg (fun Y : SL(2, ZMod M) => Y.1 i j) hCm
    simp only [slMod_val] at hc
    simp only [Matrix.sub_apply, Int.cast_sub]
    have h1 : (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod M) =
        ((1 : SL(2, ZMod M)).1 i j) := by
      fin_cases i <;> fin_cases j <;> simp
    rw [hc, h1, sub_self]
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (hC_sub_dvd i j).choose
  have hC_eq : C.1 = 1 + (M : ℤ) • D := by
    ext i j
    have hd := (hC_sub_dvd i j).choose_spec
    simp only [D, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have : C.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = (M : ℤ) * (hC_sub_dvd i j).choose := hd
    linarith
  let τMat : Matrix (Fin 2) (Fin 2) ℤ := 1 + A.adjugate * D * A
  have hAτ : A * τMat = C.1 * A := by
    simp only [τMat, hC_eq, mul_add, add_mul, mul_one, one_mul, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, hM_eq, Matrix.smul_mul]
  have hτ_det : τMat.det = 1 := by
    have h1 : A.det * τMat.det = A.det * 1 := by
      rw [← Matrix.det_mul, hAτ, Matrix.det_mul, C.2, one_mul, mul_one]
    exact mul_left_cancel₀ hA_det_pos.ne' h1
  let τ : SL(2, ℤ) := ⟨τMat, hτ_det⟩
  have hγτ : ∀ z : ℍ, gl2QPosAct γ (τ • z) = C • (gl2QPosAct γ z) := by
    intro z
    rw [hact_eq (τ • z), hact_eq z, ModularGroup.sl_moeb, ModularGroup.sl_moeb, ← mul_smul,
      ← mul_smul]
    have hgl : intMatToGLReal A hA_det_pos * (τ : GL (Fin 2) ℝ) =
        (C : GL (Fin 2) ℝ) * intMatToGLReal A hA_det_pos := by
      rw [← intMatToGLReal_sl τ, ← intMatToGLReal_sl C, ← intMatToGLReal_mul, ← intMatToGLReal_mul]
      congr 1
    rw [hgl]
  -- Apply `repeated_root_of_holo_coalesce` to `u z = fCounter (γ • z)` and `v z = fCounter (γ • (τ
  -- • z))`!
  let u : ℍ → ℂ := fun z => fCounter (gl2QPosAct γ z)
  let v : ℍ → ℂ := fun z => fCounter (gl2QPosAct γ (τ • z))
  have hu_mdiff : MDiff u := by
    have hfun : u = fun z => fCounter (intMatToGLReal A hA_det_pos • z) := funext fun z => by
      simp [u, hact_eq]
    rw [hfun]
    exact fCounter_mdiff.comp (UpperHalfPlane.mdifferentiable_smul (intMatToGLReal_det_pos A
      hA_det_pos))
  have hv_mdiff : MDiff v := by
    have hfun : v = fun z => fCounter (C • (intMatToGLReal A hA_det_pos • z)) :=
      funext fun z => by
        change fCounter (gl2QPosAct γ (τ • z)) = fCounter (C • (intMatToGLReal A hA_det_pos • z))
        rw [hγτ z, hact_eq z]
    rw [hfun]
    exact fCounter_mdiff.comp ((mdifferentiable_sl2z_smul C).comp
      (UpperHalfPlane.mdifferentiable_smul (intMatToGLReal_det_pos A hA_det_pos)))
  have hneq : ∃ z₁ : ℍ, u z₁ ≠ v z₁ := by
    have hnot_fix : ¬ ∀ w : ℍ, fCounter (C • w) = fCounter w := fun hf =>
      hC_not_nc ((fCounter_stabilizer_eq_gammaNC C).mp hf)
    push Not at hnot_fix
    obtain ⟨w₁, hw₁⟩ := hnot_fix
    refine ⟨(gl2QToReal γ.1)⁻¹ • w₁, ?_⟩
    change fCounter (gl2QPosAct γ ((gl2QToReal γ.1)⁻¹ • w₁)) ≠
      fCounter (gl2QPosAct γ (τ • ((gl2QToReal γ.1)⁻¹ • w₁)))
    rw [hγτ]
    have hgw₁ : gl2QPosAct γ ((gl2QToReal γ.1)⁻¹ • w₁) = w₁ := by
      simp only [gl2QPosAct, smul_inv_smul]
    rw [hgw₁]
    exact hw₁.symm
  have hcoal : u z₀ = v z₀ := by
    change fCounter (gl2QPosAct γ z₀) = fCounter (gl2QPosAct γ (τ • z₀))
    rw [hγτ, hγz₀]
    simp only [fCounter, jInv_sl2z_invariant, hw₀, sub_self, zero_mul]
  have hu_root : ∀ z : ℍ, (evalAt (liftPolyJ P) z).eval (u z) = 0 := fun z => by
    rw [evalAt_liftPolyJ]; exact hPvan z
  have hv_root : ∀ z : ℍ, (evalAt (liftPolyJ P) z).eval (v z) = 0 := fun z => by
    rw [evalAt_liftPolyJ, ← jInv_sl2z_invariant τ z]; exact hPvan (τ • z)
  have hderiv0 := repeated_root_of_holo_coalesce (mdiff_coeff_liftPolyJ P) hu_mdiff hv_mdiff
    hneq hcoal hu_root hv_root
  rw [evalAt_liftPolyJ] at hderiv0
  have hnot_sep : ¬ (evalX P (jInv z₀)).Separable :=
    not_separable_of_eval_and_deriv_zero (hPvan z₀) hderiv0
  exact hnot_int (hPbranch (jInv z₀) hnot_sep)

lemma not_question2_fCounter : ¬ Question2 fCounter := by
  rintro ⟨Γ₁, g, h, ⟨N, hN_pos, hN_le⟩, hg_md, hh_md, hg_inv, hh_inv, ⟨z₁, hz₁⟩,
    P, _, _, hPvan, hPbranch⟩
  obtain ⟨w₀, hw₀⟩ := exists_jInv_eq_3457_div_2
  have hnot_le : ¬ CongruenceSubgroup.Gamma N ≤ gammaNC := fun hle =>
    not_isCongruenceSubgroup_gammaNC ⟨N, hN_pos, hle⟩
  obtain ⟨τ, hτ_N, hτ_not_nc⟩ := Set.not_subset.mp hnot_le
  have hτ_Γ₁ : τ ∈ Γ₁ := hN_le hτ_N
  let u : ℍ → ℂ := fun z => g z * fCounter z + h z
  let v : ℍ → ℂ := fun z => u (τ • z)
  have hu_mdiff : MDiff u := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact ((UpperHalfPlane.mdifferentiable_iff.mp hg_md).mul
      (UpperHalfPlane.mdifferentiable_iff.mp fCounter_mdiff)).add
      (UpperHalfPlane.mdifferentiable_iff.mp hh_md)
  have hv_mdiff : MDiff v :=
    hu_mdiff.comp (mdifferentiable_sl2z_smul τ)
  have hneq : ∃ z₂ : ℍ, u z₂ ≠ v z₂ := by
    have hnot_fix : ¬ ∀ z : ℍ, fCounter (τ • z) = fCounter z := fun hf =>
      hτ_not_nc ((fCounter_stabilizer_eq_gammaNC τ).mp hf)
    push Not at hnot_fix
    obtain ⟨z₃, hz₃⟩ := hnot_fix
    -- Since `g ≢ 0` and `fCounter (τ • ·) - fCounter ≢ 0` on connected `upperHalfPlaneSet`, their
    -- product `≢ 0`!
    have hAg : AnalyticOnNhd ℂ (g ∘ ofComplex) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff.mp hg_md).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hAf : AnalyticOnNhd ℂ (fun w =>
      fCounter (τ • ofComplex w) - fCounter (ofComplex w)) upperHalfPlaneSet :=
      by
      have hfτ : MDiff (fun z : ℍ => fCounter (τ • z)) :=
        fCounter_mdiff.comp (mdifferentiable_sl2z_smul τ)
      exact ((UpperHalfPlane.mdifferentiable_iff.mp hfτ).sub
        (UpperHalfPlane.mdifferentiable_iff.mp fCounter_mdiff)).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hev_g : ∀ᶠ w in 𝓝[≠] Complex.I, g (ofComplex w) ≠ 0 :=
      eventually_ne_zero_nhdsNE_of_analytic hAg (by simp [UpperHalfPlane.upperHalfPlaneSet])
        z₁.im_pos (by simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hz₁)
    have hev_f : ∀ᶠ w in 𝓝[≠] Complex.I, fCounter (τ • ofComplex w) - fCounter (ofComplex w) ≠ 0 :=
      eventually_ne_zero_nhdsNE_of_analytic hAf (by simp [UpperHalfPlane.upperHalfPlaneSet])
        z₃.im_pos (by simpa [UpperHalfPlane.ofComplex_apply] using sub_ne_zero.mpr hz₃)
    have hev_mem : ∀ᶠ w in 𝓝[≠] Complex.I, w ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (by simp [UpperHalfPlane.upperHalfPlaneSet]))
    have hneBot : (𝓝[≠] Complex.I).NeBot := nhdsNE_neBot_complex Complex.I
    obtain ⟨w₂, hw₂, hgw₂, hfw₂⟩ := (hev_mem.and (hev_g.and hev_f)).exists
    refine ⟨ofComplex w₂, ?_⟩
    intro heq
    have hdiff : v (ofComplex w₂) - u (ofComplex w₂) =
        g (ofComplex w₂) * (fCounter (τ • ofComplex w₂) - fCounter (ofComplex w₂)) := by
      simp only [v, u, hg_inv τ hτ_Γ₁, hh_inv τ hτ_Γ₁]; ring
    rw [heq, sub_self] at hdiff
    exact mul_ne_zero hgw₂ hfw₂ hdiff.symm
  have hcoal : u w₀ = v w₀ := by
    simp only [v, u, hg_inv τ hτ_Γ₁, hh_inv τ hτ_Γ₁, fCounter, jInv_sl2z_invariant, hw₀, sub_self,
      zero_mul]
  have hu_root : ∀ z : ℍ, (evalAt (liftPolyJ P) z).eval (u z) = 0 := fun z => by
    rw [evalAt_liftPolyJ]; exact hPvan z
  have hv_root : ∀ z : ℍ, (evalAt (liftPolyJ P) z).eval (v z) = 0 := fun z => by
    rw [evalAt_liftPolyJ, ← jInv_sl2z_invariant τ z]; exact hPvan (τ • z)
  have hderiv0 := repeated_root_of_holo_coalesce (mdiff_coeff_liftPolyJ P) hu_mdiff hv_mdiff
    hneq hcoal hu_root hv_root
  rw [evalAt_liftPolyJ] at hderiv0
  have hnot_sep : ¬ (evalX P (jInv w₀)).Separable :=
    not_separable_of_eval_and_deriv_zero (hPvan w₀) hderiv0
  have hint := hPbranch (jInv w₀) hnot_sep
  rw [hw₀] at hint
  exact not_isIntegral_3457_div_2 hint

lemma not_question3_fCounter : ¬ Question3 fCounter := by
  rintro ⟨Γ₀, ⟨N, hN_pos, hN_le⟩, hQ3⟩
  obtain ⟨w₀, hw₀⟩ := exists_jInv_eq_3457_div_2
  have hw₀_0 : jInv w₀ ≠ 0 := by rw [hw₀]; norm_num
  have hw₀_1728 : jInv w₀ ≠ 1728 := by rw [hw₀]; norm_num
  obtain ⟨Q, hQ_md, hQ_inv, hQ_van, hQ_deriv_ne⟩ := hQ3 w₀ hw₀_0 hw₀_1728
  have hnot_le : ¬ CongruenceSubgroup.Gamma N ≤ gammaNC := fun hle =>
    not_isCongruenceSubgroup_gammaNC ⟨N, hN_pos, hle⟩
  obtain ⟨τ, hτ_N, hτ_not_nc⟩ := Set.not_subset.mp hnot_le
  have hτ_Γ₀ : τ ∈ Γ₀ := hN_le hτ_N
  let v : ℍ → ℂ := fun z => fCounter (τ • z)
  have hv_mdiff : MDiff v :=
    fCounter_mdiff.comp (mdifferentiable_sl2z_smul τ)
  have hneq : ∃ z₁ : ℍ, fCounter z₁ ≠ v z₁ := by
    have hnot_fix : ¬ ∀ z : ℍ, fCounter (τ • z) = fCounter z := fun hf =>
      hτ_not_nc ((fCounter_stabilizer_eq_gammaNC τ).mp hf)
    push Not at hnot_fix
    obtain ⟨z₁, hz₁⟩ := hnot_fix
    exact ⟨z₁, hz₁.symm⟩
  have hcoal : fCounter w₀ = v w₀ := by
    simp only [v, fCounter, jInv_sl2z_invariant, hw₀, sub_self, zero_mul]
  have hv_root : ∀ z : ℍ, (evalAt Q z).eval (v z) = 0 := by
    intro z
    have hQeq : evalAt Q (τ • z) = evalAt Q z := by
      ext k
      rw [evalAt, evalAt, Polynomial.coeff_map, Polynomial.coeff_map]
      exact hQ_inv k τ hτ_Γ₀ z
    rw [← hQeq]
    exact hQ_van (τ • z)
  have hderiv0 := repeated_root_of_holo_coalesce hQ_md fCounter_mdiff hv_mdiff
    hneq hcoal hQ_van hv_root
  exact hQ_deriv_ne hderiv0

lemma disproof_main :
    ¬ (∀ (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ),
      IsPrimitiveModularFunction Γ f →
      Question1 f ∨ Question2 f ∨ Question3 f) := by
  intro hmain
  rcases hmain gammaNC fCounter isPrimitiveModularFunction_fCounter with h1 | h2 | h3
  · exact not_question1_fCounter h1
  · exact not_question2_fCounter h2
  · exact not_question3_fCounter h3

end MO221018Proof

/-- Simultaneous disproof of Questions 1, 2, and 3 of MathOverflow 221018: the index-30
noncongruence subgroup `Γ = ker(χ) ≤ Γ(2)` and primitive holomorphic modular function
`f(z) = (j(z) - 3457/2) * g(z)` (with `16 g⁵ = λ`) satisfy all hypotheses of
`IsPrimitiveModularFunction` yet ramify over `j = 3457/2 ∉ 𝒪` under every `GL₂⁺(ℚ)`-translate,
every congruence affine modification `g f + h`, and every congruence base `Γ₀`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221018.main) :=
  MO221018Proof.disproof_main
