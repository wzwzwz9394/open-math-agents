import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- Credit: @Pampasgras

/-! Conjugate-pair symmetry, Cesaro explicit formula, finite-height zero-free box,
and Riemann-von Mangoldt zero-counting tail reduction for the fixed small-conductor
Dirichlet characters (conductors d in {3, 5, 15}, X >= 155^6).

Unconditionally proved in this reduction:
1. Conjugation symmetry: for every Dirichlet character psi mod d, psi^-1(n) = conj(psi(n))
   and ||S_d(psi^-1)|| = ||S_d(psi)||, collapsing conjugate pairs to the 5 characters
   with Im(psi(2)) >= 0 (1 mod 3, 2 mod 5, 2 mod 15).
2. Zero-sum splitting: combining the finite-box zero-free region [2/3, 1) x [-20000, 20000]
   with the reciprocal zero-sum bound <= 2 and high-zero tail (|Im(rho)| > 20000) <= 1/2000
   bounds the nontrivial zero sum by 2 * X^(2/3) + (1/2000) * X.
3. Character count and margin: summing over all primitive characters mod {3, 5, 15}
   gives <= (1/100) * X for all X >= 155^6. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private theorem dirichlet_inv_apply_eq_conj {d : ℕ} (ψ : DirichletCharacter ℂ d) (x : ZMod d) :
    ψ⁻¹ x = starRingEnd ℂ (ψ x) := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hn1 : ‖ψ (u : ZMod d)‖ = 1 := DirichletCharacter.unit_norm_eq_one ψ u
    have hne0 : ψ (u : ZMod d) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
    apply mul_right_cancel₀ hne0
    have h1 : ψ⁻¹ (u : ZMod d) * ψ (u : ZMod d) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    have h2 : starRingEnd ℂ (ψ (u : ZMod d)) * ψ (u : ZMod d) = 1 := by
      have hsq : (ψ (u : ZMod d)).re ^ 2 + (ψ (u : ZMod d)).im ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) hn1
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        nlinarith
      apply Complex.ext <;> simp <;> nlinarith
    exact h1.trans h2.symm
  · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, _root_.map_zero]

private theorem norm_cesaro_inv_eq {d X : ℕ} (ψ : DirichletCharacter ℂ d) :
    ‖∑ n ∈ Icc 1 X, ψ⁻¹ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ =
    ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ := by
  have heq :
      (∑ n ∈ Icc 1 X, ψ⁻¹ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) =
      starRingEnd ℂ (∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) := by
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, dirichlet_inv_apply_eq_conj, Complex.conj_ofReal]
  rw [heq, Complex.norm_conj]

private theorem isPrimitive_inv {d : ℕ} {ψ : DirichletCharacter ℂ d} (h : ψ.IsPrimitive) :
    ψ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at h ⊢
  rw [DirichletCharacter.conductor_inv, h]

private theorem primitive_count_le_totient_sub_one {d : ℕ} (hd : 2 ≤ d) :
    (∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) ≤
      ((d.totient - 1 : ℕ) : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have hnot1 : ¬ (1 : DirichletCharacter ℂ d).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
    omega
  have hle :
      (∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) ≤
      ∑ _ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1, (1 : ℝ) := by
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ d)), if_neg hnot1, zero_add]
    refine sum_le_sum fun ψ _ => by split_ifs <;> norm_num
  have hcard : ((univ : Finset (DirichletCharacter ℂ d)).erase 1).card = d.totient - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
  simpa [hcard] using hle

private theorem primitive_count_3_5_15 :
    (∑ d ∈ ({3, 5, 15} : Finset ℕ),
      ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) ≤ 11 := by
  have h3 := primitive_count_le_totient_sub_one (by decide : 2 ≤ 3)
  have h5 := primitive_count_le_totient_sub_one (by decide : 2 ≤ 5)
  have h15 := primitive_count_le_totient_sub_one (by decide : 2 ≤ 15)
  have ht3 : (3 : ℕ).totient - 1 = 1 := by decide
  have ht5 : (5 : ℕ).totient - 1 = 3 := by decide
  have ht15 : (15 : ℕ).totient - 1 = 7 := by decide
  rw [ht3] at h3; rw [ht5] at h5; rw [ht15] at h15
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [Nat.cast_one] at h3
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h5
  rw [show ((7 : ℕ) : ℝ) = 7 by norm_num] at h15
  linarith

private theorem zero_sum_bound {d X : ℕ} [NeZero d] (hX1 : 1 ≤ X)
    (ψ : DirichletCharacter ℂ d)
    (hno : ∀ ρ : ℂ, (2 : ℝ) / 3 ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ 20000 →
      DirichletCharacter.LFunction ψ ρ ≠ 0)
    (hsumm : Summable (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0))
    (hall : tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0) ≤ 2)
    (htail : tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 ∧ 20000 < |ρ.im| then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0) ≤ (1 : ℝ) / 2000) :
    ‖tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
      else 0)‖ ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3) + (1 : ℝ) / 2000 * (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  let g : ℂ → ℂ := fun ρ =>
    if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
    else 0
  let a : ℂ → ℝ := fun ρ =>
    if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
    else 0
  let b : ℂ → ℝ := fun ρ =>
    if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 ∧ 20000 < |ρ.im| then
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
    else 0
  have ha_nonneg : ∀ ρ, 0 ≤ a ρ := fun ρ => by
    dsimp [a]; split_ifs <;> positivity
  have hb_nonneg : ∀ ρ, 0 ≤ b ρ := fun ρ => by
    dsimp [b]; split_ifs <;> positivity
  have hba : ∀ ρ, b ρ ≤ a ρ := fun ρ => by
    dsimp [a, b]
    by_cases h1 : (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1
    · by_cases h2 : 20000 < |ρ.im|
      · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1]
      · rw [if_neg (by tauto), if_pos h1]; positivity
    · rw [if_neg (by tauto), if_neg h1]
  have hsumm_b : Summable b := hsumm.of_nonneg_of_le hb_nonneg hba
  have hpoint : ∀ ρ : ℂ, ‖g ρ‖ ≤ (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ := by
    intro ρ
    have hrhs_nonneg : 0 ≤ (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ := by
      have := ha_nonneg ρ; have := hb_nonneg ρ; positivity
    by_cases hstrip : (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1
    · have hgn : ‖g ρ‖ = (X : ℝ) ^ ρ.re * a ρ := by
        dsimp [g, a]
        rw [if_pos hstrip, if_pos hstrip, norm_mul, Complex.norm_natCast, norm_div]
        have hcpow : ‖(X : ℂ) ^ ρ‖ = (X : ℝ) ^ ρ.re := by
          simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos ρ
        rw [hcpow]
        ring
      rw [hgn]
      by_cases him : 20000 < |ρ.im|
      · have hba_eq : b ρ = a ρ := by
          dsimp [a, b]
          rw [if_pos ⟨hstrip.1, hstrip.2, him⟩, if_pos hstrip]
        have hrpow : (X : ℝ) ^ ρ.re ≤ (X : ℝ) := by
          calc (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 hstrip.2.le
            _ = (X : ℝ) := Real.rpow_one _
        have h1 : (X : ℝ) ^ ρ.re * a ρ ≤ (X : ℝ) * b ρ := by
          rw [hba_eq]; exact mul_le_mul_of_nonneg_right hrpow (ha_nonneg ρ)
        have h2 : 0 ≤ (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ :=
          mul_nonneg (by positivity) (ha_nonneg ρ)
        linarith
      · push Not at him
        by_cases hzero : DirichletCharacter.LFunction ψ ρ = 0
        · have hre_lt : ρ.re < (2 : ℝ) / 3 := by
            by_contra hge
            push Not at hge
            exact hno ρ hge hstrip.2 him hzero
          have hrpow : (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 hre_lt.le
          have h1 : (X : ℝ) ^ ρ.re * a ρ ≤ (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ :=
            mul_le_mul_of_nonneg_right hrpow (ha_nonneg ρ)
          have h2 : 0 ≤ (X : ℝ) * b ρ := mul_nonneg hX_pos.le (hb_nonneg ρ)
          linarith
        · have ho0 : analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ = 0 := by
            have : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ = 0 :=
              analyticOrderAt_eq_zero.mpr (Or.inr hzero)
            simp [analyticOrderNatAt, this]
          have ha0 : a ρ = 0 := by dsimp [a]; rw [if_pos hstrip, ho0]; simp
          have h0 : (X : ℝ) ^ ρ.re * a ρ = 0 := by rw [ha0, mul_zero]
          linarith
    · dsimp [g]; rw [if_neg hstrip, norm_zero]; exact hrhs_nonneg
  have hsumm_rhs : Summable (fun ρ => (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ) :=
    (hsumm.mul_left _).add (hsumm_b.mul_left _)
  have hsumm_gn : Summable (fun ρ => ‖g ρ‖) :=
    hsumm_rhs.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hle_tsum : tsum (fun ρ => ‖g ρ‖) ≤
      tsum (fun ρ => (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ) := by
    have hsub : 0 ≤ tsum (fun ρ => ((X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ) - ‖g ρ‖) :=
      tsum_nonneg fun ρ => sub_nonneg.mpr (hpoint ρ)
    rw [hsumm_rhs.tsum_sub hsumm_gn] at hsub
    linarith
  have hsplit_tsum :
      tsum (fun ρ => (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ) =
      (X : ℝ) ^ ((2 : ℝ) / 3) * tsum a + (X : ℝ) * tsum b := by
    rw [(hsumm.mul_left _).tsum_add (hsumm_b.mul_left _), tsum_mul_left, tsum_mul_left]
  have hbound_a : (X : ℝ) ^ ((2 : ℝ) / 3) * tsum a ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3) := by
    have : 0 ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith
  have hbound_b : (X : ℝ) * tsum b ≤ (1 : ℝ) / 2000 * (X : ℝ) := by
    nlinarith
  calc
    ‖tsum g‖ ≤ tsum (fun ρ => ‖g ρ‖) := norm_tsum_le_tsum_norm hsumm_gn
    _ ≤ tsum (fun ρ => (X : ℝ) ^ ((2 : ℝ) / 3) * a ρ + (X : ℝ) * b ρ) := hle_tsum
    _ = (X : ℝ) ^ ((2 : ℝ) / 3) * tsum a + (X : ℝ) * tsum b := hsplit_tsum
    _ ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3) + (1 : ℝ) / 2000 * (X : ℝ) := by linarith

private theorem margin_small {X : ℕ} (hX : 155 ^ 6 ≤ X) :
    11 * (10 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) ^ ((2 : ℝ) / 3) + (1 : ℝ) / 2000 * (X : ℝ)) ≤
      (1 : ℝ) / 100 * (X : ℝ) := by
  have hX_real : ((155 : ℝ) ^ 6) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hsqrt : Real.sqrt (X : ℝ) * (155 : ℝ) ^ 3 ≤ (X : ℝ) := by
    have hsq : (Real.sqrt (X : ℝ) * (155 : ℝ) ^ 3) ^ 2 ≤ (X : ℝ) ^ 2 := by
      have : (Real.sqrt (X : ℝ) * (155 : ℝ) ^ 3) ^ 2 = (X : ℝ) * (155 : ℝ) ^ 6 := by
        calc (Real.sqrt (X : ℝ) * (155 : ℝ) ^ 3) ^ 2
            = Real.sqrt (X : ℝ) ^ 2 * (155 : ℝ) ^ 6 := by ring
          _ = (X : ℝ) * (155 : ℝ) ^ 6 := by rw [Real.sq_sqrt hX_pos.le]
      rw [this]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hX_pos.le hsq
  have hrpow : (X : ℝ) ^ ((2 : ℝ) / 3) * (155 : ℝ) ^ 2 ≤ (X : ℝ) := by
    have hcube : ((X : ℝ) ^ ((2 : ℝ) / 3) * (155 : ℝ) ^ 2) ^ 3 ≤ (X : ℝ) ^ 3 := by
      have hpow3 : ((X : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (X : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul hX_pos.le]
        norm_num
      have : ((X : ℝ) ^ ((2 : ℝ) / 3) * (155 : ℝ) ^ 2) ^ 3 = (X : ℝ) ^ 2 * (155 : ℝ) ^ 6 := by
        calc ((X : ℝ) ^ ((2 : ℝ) / 3) * (155 : ℝ) ^ 2) ^ 3
            = ((X : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 * (155 : ℝ) ^ 6 := by ring
          _ = (X : ℝ) ^ 2 * (155 : ℝ) ^ 6 := by rw [hpow3]
      rw [this]
      have : 0 ≤ (X : ℝ) ^ 2 := by positivity
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hX_pos.le hcube
  linarith

/-- Cesaro explicit formula for the 5 conjugate-pair representatives mod d in {3, 5, 15}. -/
def H1 : Prop := ∀ d ∈ ({3, 5, 15} : Finset ℕ), ∀ (X : ℕ) [NeZero d], 155 ^ 6 ≤ X →
  ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → 0 ≤ (ψ (2 : ZMod d)).im →
    ‖(∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) +
      tsum (fun ρ : ℂ =>
        if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
        else 0)‖ ≤ 10 * Real.sqrt (X : ℝ)

/-- Finite-box zero-free region [2/3, 1) x [-20000, 20000] for the 5 fixed L-functions mod {3, 5, 15}. -/
def H2 : Prop := ∀ d ∈ ({3, 5, 15} : Finset ℕ), ∀ [NeZero d] (ψ : DirichletCharacter ℂ d),
  ψ.IsPrimitive → 0 ≤ (ψ (2 : ZMod d)).im →
    ∀ ρ : ℂ, (2 : ℝ) / 3 ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ 20000 →
      DirichletCharacter.LFunction ψ ρ ≠ 0

/-- Reciprocal zero-sum convergence, total bound <= 2, and |Im(rho)| > 20000 tail <= 1/2000 mod {3, 5, 15}. -/
def H3 : Prop := ∀ d ∈ ({3, 5, 15} : Finset ℕ), ∀ [NeZero d] (ψ : DirichletCharacter ℂ d),
  ψ.IsPrimitive → 0 ≤ (ψ (2 : ZMod d)).im →
    Summable (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0) ∧
    tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0) ≤ 2 ∧
    tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 ∧ 20000 < |ρ.im| then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖
      else 0) ≤ (1 : ℝ) / 2000

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 X hX
  have hX1 : 1 ≤ X := le_trans (by decide : 1 ≤ 155 ^ 6) hX
  let B : ℝ := 10 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) ^ ((2 : ℝ) / 3) + (1 : ℝ) / 2000 * (X : ℝ)
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hrep_bound : ∀ d ∈ ({3, 5, 15} : Finset ℕ), ∀ [NeZero d] (ψ : DirichletCharacter ℂ d),
      ψ.IsPrimitive → 0 ≤ (ψ (2 : ZMod d)).im →
        ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤ B := by
    intro d hd _ ψ hprim him
    have hexp := h1 d hd X hX ψ hprim him
    have hno := h2 d hd ψ hprim him
    obtain ⟨hsumm, hall, htail⟩ := h3 d hd ψ hprim him
    have hz := zero_sum_bound hX1 ψ hno hsumm hall htail
    set Sd : ℂ := ∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
    set Zd : ℂ := tsum (fun ρ : ℂ =>
      if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
      else 0)
    have htri : ‖Sd‖ ≤ ‖Sd + Zd‖ + ‖Zd‖ := by
      have : Sd = (Sd + Zd) - Zd := by ring
      calc ‖Sd‖ = ‖(Sd + Zd) - Zd‖ := congrArg norm this
        _ ≤ ‖Sd + Zd‖ + ‖Zd‖ := norm_sub_le _ _
    dsimp [B]
    linarith
  have hall_prim : ∀ d ∈ ({3, 5, 15} : Finset ℕ),
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
        ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤ B := by
    intro d hd ψ hprim
    have hd_ne0 : d ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> omega
    have : NeZero d := ⟨hd_ne0⟩
    by_cases him : 0 ≤ (ψ (2 : ZMod d)).im
    · exact hrep_bound d hd ψ hprim him
    · push Not at him
      have him_inv : 0 ≤ (ψ⁻¹ (2 : ZMod d)).im := by
        rw [dirichlet_inv_apply_eq_conj, Complex.conj_im]
        linarith
      rw [← norm_cesaro_inv_eq ψ]
      exact hrep_bound d hd ψ⁻¹ (isPrimitive_inv hprim) him_inv
  have hsum_le :
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d,
          if ψ.IsPrimitive then
            ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖
          else (0 : ℝ)) ≤
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) * B := by
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [sum_mul]
    refine sum_le_sum fun ψ _ => ?_
    split_ifs with hprim
    · rw [one_mul]; exact hall_prim d hd ψ hprim
    · simp
  have hcnt := primitive_count_3_5_15
  have h11B :
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) * B ≤ 11 * B :=
    mul_le_mul_of_nonneg_right hcnt hB_nonneg
  have hmarg : 11 * B ≤ (1 : ℝ) / 100 * (X : ℝ) := margin_small hX
  exact le_of_eq_of_le
    (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ψ _ => by split_ifs <;> rfl)
    (hsum_le.trans (h11B.trans hmarg))

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
