import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H2

open Matrix Finset Filter
open scoped BigOperators Topology

private lemma card_sl5_zmod (p : ℕ) (hp : p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) * (p - 1) =
      (p ^ 5 - 1) * (p ^ 5 - p) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : GL (Fin 5) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
  have hsurj : Function.Surjective φ := Matrix.GeneralLinearGroup.det_surjective
  let eKer : SpecialLinearGroup (Fin 5) (ZMod p) ≃ φ.ker :=
    { toFun := fun g => ⟨Matrix.SpecialLinearGroup.toGL g, Matrix.SpecialLinearGroup.coeToGL_det g⟩
      invFun := fun g => ⟨(g.1 : Matrix (Fin 5) (Fin 5) (ZMod p)), by
        have h := congrArg Units.val g.2
        simpa [φ, Matrix.GeneralLinearGroup.det] using h⟩
      left_inv := fun g => by ext i j; rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        rfl }
  let eQuot : (GL (Fin 5) (ZMod p) ⧸ φ.ker) ≃* (ZMod p)ˣ :=
    QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hlag : Nat.card φ.ker * φ.ker.index = Nat.card (GL (Fin 5) (ZMod p)) := by
    rw [mul_comm]
    exact Subgroup.index_mul_card φ.ker
  have hidx : φ.ker.index = p - 1 := by
    rw [Subgroup.index_eq_card, Nat.card_congr eQuot.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hker : Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) = Nat.card φ.ker :=
    Nat.card_congr eKer
  have hgl : Nat.card (GL (Fin 5) (ZMod p)) =
      (p ^ 5 - 1) * (p ^ 5 - p) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) := by
    rw [Matrix.card_GL_field 5, ZMod.card, Fin.prod_univ_five]
    simp [pow_zero, pow_one]
  rw [hker, ← hidx, hlag, hgl]

lemma sl5_prod_density (p : ℕ) (hp : p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
      SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ) =
      ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
       (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hpos.ne'
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hcard := card_sl5_zmod p hp
  have hcardR : (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) * ((p : ℝ) - 1) =
      ((p : ℝ) ^ 5 - 1) * ((p : ℝ) ^ 5 - (p : ℝ)) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 2) *
      ((p : ℝ) ^ 5 - (p : ℝ) ^ 3) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 4) := by
    have h0 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    have h1 : p ≤ p ^ 5 := by
      simpa [pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 5)
    have h2 : p ^ 2 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 5)
    have h3 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 5)
    have h4 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 5)
    have hcast : ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) * (p - 1) : ℕ) : ℝ) =
        (((p ^ 5 - 1) * (p ^ 5 - p) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast [Nat.cast_sub hp1, Nat.cast_sub h0, Nat.cast_sub h1, Nat.cast_sub h2,
      Nat.cast_sub h3, Nat.cast_sub h4] at hcast
    exact hcast
  have hsl : (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (24 : ℕ) =
      (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
      (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹) := by
    have hval : (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) =
        ((p : ℝ) ^ 5 - 1) * ((p : ℝ) ^ 5 - (p : ℝ)) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 2) *
        ((p : ℝ) ^ 5 - (p : ℝ) ^ 3) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 4) / ((p : ℝ) - 1) :=
      eq_div_of_mul_eq hpm1_ne hcardR
    rw [hval]
    field_simp [hp_ne, hpm1_ne]
  rw [Nat.card_prod, Nat.cast_mul]
  calc ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) *
        (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ)) / (p : ℝ) ^ (48 : ℕ)
      = ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (24 : ℕ)) ^ 2 := by
        field_simp [hp_ne]
    _ = ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2 := by
        rw [hsl]

private lemma euler_factor_pos {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    0 < 1 - ((p : ℝ) ^ k)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ k := by
    calc (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (2 : ℕ) := by gcongr
      _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hlt : ((p : ℝ) ^ k)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith [show (1 : ℝ) < (2 : ℝ) ^ (2 : ℕ) by norm_num]
  linarith

private lemma euler_prod_inv_ge_one (M k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹ := by
  have hpos : 0 < ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) :=
    Finset.prod_pos fun p hp => euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk
  have hle : ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) ≤ 1 := by
    refine Finset.prod_le_one
      (fun p hp => (euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk).le)
      (fun p _ => ?_)
    have hnn : 0 ≤ ((p : ℝ) ^ k)⁻¹ := by positivity
    linarith
  exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩

private lemma tendsto_prod_primesBelow_inv_to_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) := by
  have hs : 1 < ((k : ℂ)).re := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simpa using (show (1 : ℝ) < (k : ℝ) by linarith)
  have hc := riemannZeta_eulerProduct hs
  have hre : Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hc
  refine hre.congr fun M => ?_
  have hterm : ∀ p ∈ Nat.primesBelow M,
      (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹ = (((1 - ((p : ℝ) ^ k)⁻¹)⁻¹ : ℝ) : ℂ) := by
    intro p _
    have hcpow : (p : ℂ) ^ (-(k : ℂ)) = ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hcpow]
    push_cast
    rfl
  rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_inv_distrib]

private lemma riemannZeta_nat_re_ge_one (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (riemannZeta (k : ℂ)).re :=
  ge_of_tendsto' (tendsto_prod_primesBelow_inv_to_zeta k hk) (fun M => euler_prod_inv_ge_one M k hk)

private lemma tendsto_prod_primesBelow_inv_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))
      atTop (𝓝 ((riemannZeta (k : ℂ)).re)⁻¹) := by
  have hz : (riemannZeta (k : ℂ)).re ≠ 0 := by linarith [riemannZeta_nat_re_ge_one k hk]
  simpa only [inv_inv] using (tendsto_prod_primesBelow_inv_to_zeta k hk).inv₀ hz

private lemma tendsto_sl5_tamagawa_eulerProduct :
    Tendsto (fun M : ℕ =>
      ((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow M,
        ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
         (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2)
      atTop (𝓝 1) := by
  have h2 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 2).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 2 (by decide)
  have h3 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 3).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 3 (by decide)
  have h4 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 4).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 4 (by decide)
  have h5 : Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 5).re)⁻¹) := by
    simpa using tendsto_prod_primesBelow_inv_zeta 5 (by decide)
  have hprod4 := ((h2.mul h3).mul h4).mul h5
  have hsq := hprod4.pow 2
  have hmul := hsq.const_mul
    (((riemannZeta 2).re * (riemannZeta 3).re *
      (riemannZeta 4).re * (riemannZeta 5).re) ^ 2)
  have hz2 : (riemannZeta 2).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 2 (by decide)
    norm_num at this
    linarith
  have hz3 : (riemannZeta 3).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 3 (by decide)
    norm_num at this
    linarith
  have hz4 : (riemannZeta 4).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 4 (by decide)
    norm_num at this
    linarith
  have hz5 : (riemannZeta 5).re ≠ 0 := by
    have := riemannZeta_nat_re_ge_one 5 (by decide)
    norm_num at this
    linarith
  have hlim_eq :
      ((riemannZeta 2).re * (riemannZeta 3).re *
        (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      (((riemannZeta 2).re)⁻¹ * ((riemannZeta 3).re)⁻¹ *
        ((riemannZeta 4).re)⁻¹ * ((riemannZeta 5).re)⁻¹) ^ 2 = 1 := by
    field_simp [hz2, hz3, hz4, hz5]
  rw [hlim_eq] at hmul
  refine hmul.congr fun M => ?_
  simp only [Finset.prod_pow, Finset.prod_mul_distrib]


private noncomputable def sieveFactor (N : ℕ) : ℝ :=
  (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
    ∏ p ∈ Nat.primesBelow N,
      ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
        SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)))

theorem sieve_ge_one (N : ℕ) : 1 ≤ sieveFactor N := by
  let factor (p : ℕ) :=
    ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
     (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2
  let z : ℝ :=
    ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2
  have hterm : ∀ p : ℕ, p.Prime → factor p ≤ 1 := by
    intro p hp
    have aux (k : ℕ) (hk : 2 ≤ k) :
        0 ≤ 1 - ((p : ℝ) ^ k)⁻¹ ∧ 1 - ((p : ℝ) ^ k)⁻¹ ≤ 1 :=
      ⟨(euler_factor_pos hp hk).le, sub_le_self _ (by positivity)⟩
    obtain ⟨h2₀, h2₁⟩ := aux 2 (by decide)
    obtain ⟨h3₀, h3₁⟩ := aux 3 (by decide)
    obtain ⟨h4₀, h4₁⟩ := aux 4 (by decide)
    obtain ⟨h5₀, h5₁⟩ := aux 5 (by decide)
    dsimp [factor]
    calc _ ≤ ((1 : ℝ) * 1 * 1 * 1) ^ 2 := by gcongr <;> positivity
         _ = 1 := by norm_num
  have hs : sieveFactor N = z * ∏ p ∈ Nat.primesBelow N, factor p := by
    unfold sieveFactor
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    exact sl5_prod_density p (Nat.prime_of_mem_primesBelow hp)
  rw [hs]
  apply le_of_tendsto (f := fun M : ℕ => z * ∏ p ∈ Nat.primesBelow M, factor p)
    tendsto_sl5_tamagawa_eulerProduct
  filter_upwards [eventually_ge_atTop N] with M hM
  apply mul_le_mul_of_nonneg_left _ (by dsimp [z]; positivity)
  apply Finset.prod_le_prod_of_subset_of_le_one
  · intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨hp.1.trans_le hM, hp.2⟩
  · intro p _
    dsimp [factor]
    positivity
  · intro p hp _
    exact hterm p (Nat.prime_of_mem_primesBelow hp)

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H2.sieve_ge_one
