import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Chebyshev

-- Reduction SatoTateConjecture.satoTate_conjecture.R2.H2.R1 of step SatoTateConjecture.satoTate_conjecture.R2.H2
-- Credit: @ywb10150011

/-
# Weyl Equidistribution Criterion for the Sato–Tate Semicircular Measure

This reduction formalizes the classical Weyl / Serre equidistribution criterion for
`SatoTateConjecture.satoTate_conjecture.R2.H2` (non-CM integral short Weierstrass curves
`y² = x³ + A x + B` over `ℚ`), proving unconditionally:
1. **Chebyshev `U_k` semicircular orthogonality** (`integral_chebU_zero`, `integral_chebU_succ`):
   `(2 / π) ∫_{-1}^{1} U_0(x) √(1 - x²) dx = 1` and `(2 / π) ∫_{-1}^{1} U_k(x) √(1 - x²) dx = 0`
   for all `k ≥ 1`, via the trigonometric identity `U_k(cos θ) sin θ = sin ((k + 1) θ)` and
   `x = cos θ` change of variables on `[0, π]`.
2. **Polynomial basis decomposition** (`exists_chebU_decomp`):
   Every `P : ℝ[X]` is a finite `ℝ`-linear combination of `U_0, …, U_{deg P}`.
3. **Weierstrass transfer to all continuous functions on `[-1, 1]`** (`tendsto_primeAvg_continuous`):
   Using `exists_polynomial_near_of_continuousOn` together with the Hasse bound (`H1`, so
   `t_p ∈ [-1, 1]` for all but finitely many primes) and Chebyshev moment vanishing (`H2`).
4. **Continuous trapezoid sandwiching** (`trapUp`, `trapLo`, `tendsto_indicator_of_continuous`):
   Approximating `1_{[a, b]}` from above and below on `[-1, 1]` by continuous piecewise-linear
   trapezoids whose Sato–Tate integrals differ from `satoTateMeasure a b` by at most `2 δ`.

This splits `R2.H2` cleanly without strengthening into two classical theorems:
- `H1`: Hasse's bound `|normTrace A B p| ≤ 1` for primes `p ≥ 5` not dividing `4 A³ + 27 B²`.
- `H2`: Prime-average vanishing of `chebU k (normTrace A B p)` for every `k ≥ 1` (the exact
  output of potential automorphy of `Sym^k E`, Barnet-Lamb–Geraghty–Harris–Taylor 2011).
-/

open scoped BigOperators Topology Polynomial
open Filter SatoTateConjecture

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1

-- ============================================================================
-- Section 1: Chebyshev polynomials U_k and semicircular orthogonality
-- ============================================================================

/-- Chebyshev polynomials of the second kind `U_k ∈ ℝ[X]`. -/
private noncomputable def chebU : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.C 2 * Polynomial.X
  | k + 2 => Polynomial.C 2 * Polynomial.X * chebU (k + 1) - chebU k

private lemma chebU_eq_U : ∀ k : ℕ, chebU k = Polynomial.Chebyshev.U ℝ (k : ℤ)
  | 0 => by simp [chebU, Polynomial.Chebyshev.U_zero]
  | 1 => by simp [chebU, Polynomial.Chebyshev.U_one, Polynomial.C_ofNat]
  | k + 2 => by
    have ih1 := chebU_eq_U (k + 1)
    have ih0 := chebU_eq_U k
    rw [chebU, ih1, ih0]
    have h := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
    push_cast
    simp [Polynomial.C_ofNat, h]

/-- The Sato–Tate semicircular density `(2 / π) √(1 - x²)` on `[-1, 1]`. -/
private noncomputable def stDensity (x : ℝ) : ℝ :=
  2 / Real.pi * Real.sqrt (1 - x ^ 2)

private lemma stDensity_nonneg (x : ℝ) : 0 ≤ stDensity x := by
  unfold stDensity
  positivity

private lemma stDensity_le_one (x : ℝ) : stDensity x ≤ 1 := by
  unfold stDensity
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
  have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg x]
  have hsqrt0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  nlinarith

private lemma continuous_stDensity : Continuous stDensity := by
  unfold stDensity
  fun_prop

private lemma chebU_cos_mul_sin :
    ∀ k : ℕ, ∀ θ : ℝ, (chebU k).eval (Real.cos θ) * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ)
  | 0, θ => by simp [chebU]
  | 1, θ => by
    simp only [chebU, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := Real.sin_two_mul θ
    have h2 : (((1 + 1 : ℕ) : ℝ) * θ) = 2 * θ := by norm_num
    rw [h2]
    linarith
  | k + 2, θ => by
    have ih1 := chebU_cos_mul_sin (k + 1) θ
    have ih0 := chebU_cos_mul_sin k θ
    simp only [chebU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmul : (2 * Real.cos θ * (chebU (k + 1)).eval (Real.cos θ) - (chebU k).eval (Real.cos θ)) *
        Real.sin θ =
        2 * Real.cos θ * ((chebU (k + 1)).eval (Real.cos θ) * Real.sin θ) -
        (chebU k).eval (Real.cos θ) * Real.sin θ := by ring
    rw [hmul, ih1, ih0]
    have hadd : Real.sin (((k + 2 : ℕ) : ℝ) * θ + θ) =
        Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ +
        Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_add _ _
    have hsub : Real.sin (((k + 2 : ℕ) : ℝ) * θ - θ) =
        Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ -
        Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := Real.sin_sub _ _
    have ha : (((k + 2 : ℕ) : ℝ) * θ + θ) = ((k + 3 : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : (((k + 2 : ℕ) : ℝ) * θ - θ) = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [ha] at hadd
    rw [hb] at hsub
    linarith

private lemma integral_semicircle_eq_cos (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    (∫ x in (-1 : ℝ)..1, g x * stDensity x) =
      2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun x => g x * stDensity x)
    Real.continuous_cos.continuousOn
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    ((by fun_prop : Continuous fun θ => -Real.sin θ).continuousOn)
    (by
      have hmaps : Set.MapsTo Real.cos (Set.uIcc 0 Real.pi) (Set.Icc (-1 : ℝ) 1) :=
        fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hcont : ContinuousOn (fun x => g x * stDensity x) (Set.Icc (-1 : ℝ) 1) :=
        hg.mul continuous_stDensity.continuousOn
      exact hcont.mono (Set.image_subset_iff.mpr hmaps))
  rw [Real.cos_zero, Real.cos_pi] at hsub
  rw [intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg : ∫ x in (-1 : ℝ)..1, g x * stDensity x =
      -(∫ θ in (0 : ℝ)..Real.pi, (g (Real.cos θ) * stDensity (Real.cos θ)) * (-Real.sin θ)) := by
    linarith
  rw [hneg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin_nonneg]
  simp only [stDensity, hsqrt]
  ring

private lemma integral_chebU_zero :
    (∫ x in (-1 : ℝ)..1, (chebU 0).eval x * stDensity x) = 1 := by
  rw [integral_semicircle_eq_cos (fun x => (chebU 0).eval x) (by fun_prop)]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4)
        ((chebU 0).eval (Real.cos θ) * Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have ha : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ ha
      have hc := hb.div_const (4 : ℝ)
      exact hc.congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    simp only [chebU, Polynomial.eval_one, one_mul]
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  have hint : IntervalIntegrable (fun θ : ℝ => (chebU 0).eval (Real.cos θ) * Real.sin θ ^ 2)
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => (chebU 0).eval (Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.sin_two_mul, Real.sin_pi]

private lemma integral_chebU_succ (k : ℕ) (hk : 1 ≤ k) :
    (∫ x in (-1 : ℝ)..1, (chebU k).eval x * stDensity x) = 0 := by
  rw [integral_semicircle_eq_cos (fun x => (chebU k).eval x) (by fun_prop)]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun t =>
    Real.sin ((k : ℝ) * t) / (2 * (k : ℝ)) -
      Real.sin (((k + 2 : ℕ) : ℝ) * t) / (2 * ((k + 2 : ℕ) : ℝ))
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((chebU k).eval (Real.cos θ) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (2 * (k : ℝ)))
        (Real.cos ((k : ℝ) * θ) / 2) θ := by
      have ha : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hb := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ha).div_const (2 * (k : ℝ))
      exact hb.congr_deriv (by field_simp [hk_ne])
    have hd2 : HasDerivAt (fun t : ℝ => Real.sin (((k + 2 : ℕ) : ℝ) * t) / (2 * ((k + 2 : ℕ) : ℝ)))
        (Real.cos (((k + 2 : ℕ) : ℝ) * θ) / 2) θ := by
      have ha : HasDerivAt (fun t : ℝ => ((k + 2 : ℕ) : ℝ) * t) ((k + 2 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((k + 2 : ℕ) : ℝ)
      have hb := ((Real.hasDerivAt_sin (((k + 2 : ℕ) : ℝ) * θ)).comp θ ha).div_const
        (2 * ((k + 2 : ℕ) : ℝ))
      exact hb.congr_deriv (by field_simp [hk2_ne])
    refine (hd1.sub hd2).congr_deriv ?_
    have htrig : (chebU k).eval (Real.cos θ) * Real.sin θ ^ 2 =
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [sq, ← mul_assoc, chebU_cos_mul_sin]
    rw [htrig]
    have hcos_sub := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
    have hcos_add := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
    have h1 : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [h1] at hcos_sub
    rw [h2] at hcos_add
    linarith
  have hint : IntervalIntegrable (fun θ : ℝ => (chebU k).eval (Real.cos θ) * Real.sin θ ^ 2)
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => (chebU k).eval (Real.cos θ) * Real.sin θ ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, mul_zero, Real.sin_zero, zero_div, Real.sin_nat_mul_pi, sub_self, mul_zero]

private lemma chebU_natDegree_and_leadingCoeff :
    ∀ k : ℕ, (chebU k).natDegree = k ∧ (chebU k).leadingCoeff = (2 : ℝ) ^ k
  | 0 => by simp [chebU]
  | 1 => by
    simp [chebU, Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)]
  | k + 2 => by
    have ⟨hd1, hl1⟩ := chebU_natDegree_and_leadingCoeff (k + 1)
    have ⟨hd0, _⟩ := chebU_natDegree_and_leadingCoeff k
    have h2X_deg : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)
    have h2X_lc : (Polynomial.C (2 : ℝ) * Polynomial.X).leadingCoeff = 2 := by
      simp [Polynomial.leadingCoeff_mul]
    have h2X_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 := by
      intro h
      have := congrArg Polynomial.leadingCoeff h
      simp [h2X_lc] at this
    have h1_ne : chebU (k + 1) ≠ 0 := by
      intro h
      have := congrArg Polynomial.leadingCoeff h
      rw [hl1, Polynomial.leadingCoeff_zero] at this
      exact (by positivity : (0 : ℝ) < 2 ^ (k + 1)).ne' this
    have hmul_deg : (Polynomial.C (2 : ℝ) * Polynomial.X * chebU (k + 1)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_mul h2X_ne h1_ne, h2X_deg, hd1]
      omega
    have hmul_lc : (Polynomial.C (2 : ℝ) * Polynomial.X * chebU (k + 1)).leadingCoeff = 2 ^ (k + 2) := by
      rw [Polynomial.leadingCoeff_mul, h2X_lc, hl1]
      ring
    have hlt : (chebU k).natDegree < (Polynomial.C (2 : ℝ) * Polynomial.X * chebU (k + 1)).natDegree := by
      omega
    refine ⟨?_, ?_⟩
    · rw [chebU, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
    · rw [chebU, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt), hmul_lc]

private lemma exists_chebU_decomp :
    ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree ≤ n →
      ∃ c : Fin (n + 1) → ℝ, P = ∑ k : Fin (n + 1), Polynomial.C (c k) * chebU k.1
  | 0, P, hP => by
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [chebU, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  | n + 1, P, hP => by
    let α : ℝ := P.coeff (n + 1) / (2 : ℝ) ^ (n + 1)
    let Q : ℝ[X] := P - Polynomial.C α * chebU (n + 1)
    have ⟨hd, hl⟩ := chebU_natDegree_and_leadingCoeff (n + 1)
    have hQ_deg : Q.natDegree ≤ n := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · refine Nat.le_of_lt_succ (lt_of_le_of_ne ?_ ?_)
        · have hterm_deg : (Polynomial.C α * chebU (n + 1)).natDegree ≤ n + 1 :=
            (Polynomial.natDegree_C_mul_le α _).trans hd.le
          exact (Polynomial.natDegree_sub_le P _).trans (max_le hP hterm_deg)
        · intro heq
          change Q.natDegree = n + 1 at heq
          have hlc_ne : Q.coeff (n + 1) ≠ 0 := by
            rw [← heq]
            exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
          have hlc_zero : Q.coeff (n + 1) = 0 := by
            simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hcoeff : (chebU (n + 1)).coeff (n + 1) = (2 : ℝ) ^ (n + 1) := by
              simpa [Polynomial.leadingCoeff, hd] using hl
            rw [hcoeff]
            dsimp [α]
            field_simp [pow_ne_zero (n + 1) (by norm_num : (2 : ℝ) ≠ 0)]
            ring
          exact hlc_ne hlc_zero
    obtain ⟨c', hQ_eq⟩ := exists_chebU_decomp n Q hQ_deg
    refine ⟨Fin.snoc c' α, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hQ_eq]
    simp [Q]

-- ============================================================================
-- Section 2: Prime average infrastructure
-- ============================================================================

/-- Normalized cubic Legendre character sum for `y² = x³ + A x + B` at `p`. -/
private noncomputable def normTrace (A B : ℤ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
      (2 * Real.sqrt (p : ℝ))
  else 0

/-- Empirical average of `f` over primes strictly below `N`. -/
private noncomputable def primeAvg (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesBelow N, f p) / ((Nat.primesBelow N).card : ℝ)

private lemma exists_primesBelow_card_ge :
    ∀ M : ℕ, ∃ N : ℕ, M ≤ (Nat.primesBelow N).card
  | 0 => ⟨0, Nat.zero_le _⟩
  | M + 1 => by
    obtain ⟨N, hN⟩ := exists_primesBelow_card_ge M
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
    refine ⟨p + 1, ?_⟩
    have hsub : Nat.primesBelow N ⊆ Nat.primesBelow (p + 1) := by
      intro q hq
      rw [Nat.mem_primesBelow] at hq ⊢
      exact ⟨by omega, hq.2⟩
    have hp_not : p ∉ Nat.primesBelow N := by
      rw [Nat.mem_primesBelow]
      omega
    have hp_in : p ∈ Nat.primesBelow (p + 1) := by
      rw [Nat.mem_primesBelow]
      exact ⟨by omega, hp⟩
    have hssub : insert p (Nat.primesBelow N) ⊆ Nat.primesBelow (p + 1) :=
      Finset.insert_subset_iff.mpr ⟨hp_in, hsub⟩
    have hcard := Finset.card_le_card hssub
    rw [Finset.card_insert_of_notMem hp_not] at hcard
    omega

private lemma primesBelow_card_tendsto_atTop :
    Tendsto (fun N : ℕ => ((Nat.primesBelow N).card : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N₀, hN₀⟩ := exists_primesBelow_card_ge M
  refine ⟨N₀, fun N hN => ?_⟩
  have hsub : Nat.primesBelow N₀ ⊆ Nat.primesBelow N := by
    intro q hq
    rw [Nat.mem_primesBelow] at hq ⊢
    exact ⟨lt_of_lt_of_le hq.1 hN, hq.2⟩
  have hle : M ≤ (Nat.primesBelow N).card := hN₀.trans (Finset.card_le_card hsub)
  exact hM.trans (Nat.cast_le.mpr hle)

private lemma primeAvg_const (c : ℝ) :
    Tendsto (primeAvg (fun _ => c)) atTop (nhds c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have h2 : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have hpos : (0 : ℝ) < ((Nat.primesBelow N).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, h2⟩)
  simp only [primeAvg, Finset.sum_const, nsmul_eq_mul]
  field_simp [hpos.ne']

private lemma primeAvg_mono {f g : ℕ → ℝ} (hfg : ∀ p, f p ≤ g p) (N : ℕ) :
    primeAvg f N ≤ primeAvg g N := by
  unfold primeAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hfg p) (Nat.cast_nonneg _)

private lemma abs_primeAvg_sub_eventually_le {f g : ℕ → ℝ} {P₀ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hfg : ∀ p, p.Prime → P₀ ≤ p → |f p - g p| ≤ ε) :
    ∀ᶠ N : ℕ in atTop, |primeAvg f N - primeAvg g N| ≤ 2 * ε := by
  let C : ℝ := ∑ p ∈ Nat.primesBelow P₀, |f p - g p|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlarge := (tendsto_atTop.mp primesBelow_card_tendsto_atTop) (max 1 (C / ε))
  filter_upwards [hlarge, eventually_ge_atTop (max 3 P₀)] with N hcard hN
  have hcard_pos : (0 : ℝ) < ((Nat.primesBelow N).card : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1) ((le_max_left _ _).trans hcard)
  have hsub : primeAvg f N - primeAvg g N =
      (∑ p ∈ Nat.primesBelow N, (f p - g p)) / ((Nat.primesBelow N).card : ℝ) := by
    simp only [primeAvg, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hsub, abs_div, abs_of_pos hcard_pos]
  have hsum_le : |∑ p ∈ Nat.primesBelow N, (f p - g p)| ≤
      C + ε * ((Nat.primesBelow N).card : ℝ) := by
    have htri := Finset.abs_sum_le_sum_abs (fun p => f p - g p) (Nat.primesBelow N)
    refine htri.trans ?_
    have hsplit : ∑ p ∈ Nat.primesBelow N, |f p - g p| =
        (∑ p ∈ (Nat.primesBelow N).filter (· < P₀), |f p - g p|) +
        (∑ p ∈ (Nat.primesBelow N).filter (fun p => ¬ p < P₀), |f p - g p|) :=
      (Finset.sum_filter_add_sum_filter_not (Nat.primesBelow N) (· < P₀) _).symm
    rw [hsplit]
    have hpart1 : ∑ p ∈ (Nat.primesBelow N).filter (· < P₀), |f p - g p| ≤ C := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp ⊢
      exact ⟨hp.2, hp.1.2⟩
    have hpart2 : ∑ p ∈ (Nat.primesBelow N).filter (fun p => ¬ p < P₀), |f p - g p| ≤
        ε * ((Nat.primesBelow N).card : ℝ) := by
      calc ∑ p ∈ (Nat.primesBelow N).filter (fun p => ¬ p < P₀), |f p - g p|
          ≤ ∑ _p ∈ (Nat.primesBelow N).filter (fun p => ¬ p < P₀), ε := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
            exact hfg p hp.1.2 (by omega)
        _ = (((Nat.primesBelow N).filter (fun p => ¬ p < P₀)).card : ℝ) * ε := by simp
        _ ≤ ((Nat.primesBelow N).card : ℝ) * ε := by
            gcongr
            exact Finset.filter_subset _ _
        _ = ε * ((Nat.primesBelow N).card : ℝ) := mul_comm _ _
    linarith
  have hC_div : C / ((Nat.primesBelow N).card : ℝ) ≤ ε := by
    rw [div_le_iff₀ hcard_pos]
    have h1 : C / ε ≤ ((Nat.primesBelow N).card : ℝ) := (le_max_right _ _).trans hcard
    linarith [(div_le_iff₀ hε).mp h1]
  calc |∑ p ∈ Nat.primesBelow N, (f p - g p)| / ((Nat.primesBelow N).card : ℝ)
      ≤ (C + ε * ((Nat.primesBelow N).card : ℝ)) / ((Nat.primesBelow N).card : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hcard_pos.le
    _ = C / ((Nat.primesBelow N).card : ℝ) + ε := by
        rw [add_div, mul_div_cancel_right₀ _ hcard_pos.ne']
    _ ≤ 2 * ε := by linarith

-- ============================================================================
-- Section 3: From Chebyshev U_k vanishing + Hasse bound to continuous functions
-- ============================================================================

private lemma tendsto_primeAvg_poly {t : ℕ → ℝ}
    (hU : ∀ k : ℕ, 1 ≤ k → Tendsto (primeAvg (fun p => (chebU k).eval (t p))) atTop (nhds 0))
    (P : ℝ[X]) :
    Tendsto (primeAvg (fun p => P.eval (t p))) atTop
      (nhds (∫ x in (-1 : ℝ)..1, P.eval x * stDensity x)) := by
  obtain ⟨c, hP⟩ := exists_chebU_decomp P.natDegree P le_rfl
  have heval : ∀ x : ℝ, P.eval x = ∑ k : Fin (P.natDegree + 1), c k * (chebU k.1).eval x := by
    intro x
    conv_lhs => rw [hP]
    simp [Polynomial.eval_finsetSum]
  have havg_eq : ∀ N : ℕ, primeAvg (fun p => P.eval (t p)) N =
      ∑ k : Fin (P.natDegree + 1), c k * primeAvg (fun p => (chebU k.1).eval (t p)) N := by
    intro N
    simp only [primeAvg, heval, Finset.sum_div, mul_div_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
  have hint_eq : (∫ x in (-1 : ℝ)..1, P.eval x * stDensity x) =
      ∑ k : Fin (P.natDegree + 1), c k * ∫ x in (-1 : ℝ)..1, (chebU k.1).eval x * stDensity x := by
    have hfun : (fun x => P.eval x * stDensity x) =
        fun x => ∑ k : Fin (P.natDegree + 1), (c k * ((chebU k.1).eval x * stDensity x)) := by
      ext x
      rw [heval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro k _
      exact (continuous_const.mul (((chebU k.1).continuous).mul continuous_stDensity)).intervalIntegrable _ _
  change Tendsto (fun N : ℕ => primeAvg (fun p => P.eval (t p)) N) atTop _
  simp_rw [havg_eq]
  rw [hint_eq]
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  refine Tendsto.const_mul (c k) ?_
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [hk0, integral_chebU_zero]
    simpa [chebU] using primeAvg_const 1
  · rw [integral_chebU_succ k.1 hkpos]
    exact hU k.1 hkpos

private lemma tendsto_primeAvg_continuous {t : ℕ → ℝ} {P₀ : ℕ}
    (hbound : ∀ p : ℕ, p.Prime → P₀ ≤ p → |t p| ≤ 1)
    (hU : ∀ k : ℕ, 1 ≤ k → Tendsto (primeAvg (fun p => (chebU k).eval (t p))) atTop (nhds 0))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (primeAvg (fun p => g (t p))) atTop
      (nhds (∫ x in (-1 : ℝ)..1, g x * stDensity x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1 : ℝ) 1 g hg (ε / 5) (by positivity)
  have havg_diff : ∀ᶠ N : ℕ in atTop,
      |primeAvg (fun p => g (t p)) N - primeAvg (fun p => P.eval (t p)) N| ≤ 2 * (ε / 5) := by
    refine abs_primeAvg_sub_eventually_le (P₀ := P₀) (by positivity : 0 < ε / 5) fun p hp hp0 => ?_
    have hmem : t p ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hbound p hp hp0)
    rw [abs_sub_comm]
    exact (hP (t p) hmem).le
  have hpoly_lim : ∀ᶠ N : ℕ in atTop,
      |primeAvg (fun p => P.eval (t p)) N - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x| < ε / 5 := by
    have hlim := (Metric.tendsto_atTop.mp (tendsto_primeAvg_poly hU P)) (ε / 5) (by positivity)
    exact Filter.eventually_atTop.mpr hlim
  have hint_diff : |(∫ x in (-1 : ℝ)..1, g x * stDensity x) -
      (∫ x in (-1 : ℝ)..1, P.eval x * stDensity x)| ≤ ε / 5 := by
    have hg_int : IntervalIntegrable (fun x => g x * stDensity x) MeasureTheory.volume (-1 : ℝ) 1 :=
      (hg.mul continuous_stDensity.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hP_int : IntervalIntegrable (fun x => P.eval x * stDensity x) MeasureTheory.volume (-1 : ℝ) 1 :=
      ((P.continuous).mul continuous_stDensity).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hg_int hP_int]
    have habs_le : |∫ x in (-1 : ℝ)..1, (g x * stDensity x - P.eval x * stDensity x)| ≤
        ∫ x in (-1 : ℝ)..1, (ε / 5) * stDensity x := by
      calc |∫ x in (-1 : ℝ)..1, (g x * stDensity x - P.eval x * stDensity x)|
          ≤ ∫ x in (-1 : ℝ)..1, |g x * stDensity x - P.eval x * stDensity x| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ x in (-1 : ℝ)..1, (ε / 5) * stDensity x := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hg_int.sub hP_int).abs
              ((continuous_const.mul continuous_stDensity).intervalIntegrable _ _)
              fun x hx => ?_
            have h1 : g x * stDensity x - P.eval x * stDensity x = (g x - P.eval x) * stDensity x := by
              ring
            rw [h1, abs_mul, abs_of_nonneg (stDensity_nonneg x), abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (hP x hx).le (stDensity_nonneg x)
    have hconst : (∫ x in (-1 : ℝ)..1, (ε / 5) * stDensity x) = ε / 5 := by
      rw [intervalIntegral.integral_const_mul]
      have h1 : (∫ x in (-1 : ℝ)..1, stDensity x) = 1 := by
        simpa [chebU] using integral_chebU_zero
      rw [h1, mul_one]
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (havg_diff.and hpoly_lim)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.dist_eq]
  have htri : |primeAvg (fun p => g (t p)) N - ∫ x in (-1 : ℝ)..1, g x * stDensity x| ≤
      |primeAvg (fun p => g (t p)) N - primeAvg (fun p => P.eval (t p)) N| +
      |primeAvg (fun p => P.eval (t p)) N - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x| +
      |(∫ x in (-1 : ℝ)..1, g x * stDensity x) - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x| := by
    have hsplit : primeAvg (fun p => g (t p)) N - ∫ x in (-1 : ℝ)..1, g x * stDensity x =
        (primeAvg (fun p => g (t p)) N - primeAvg (fun p => P.eval (t p)) N) +
        (primeAvg (fun p => P.eval (t p)) N - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x) -
        ((∫ x in (-1 : ℝ)..1, g x * stDensity x) - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x) := by
      ring
    rw [hsplit]
    have ha := abs_sub
      ((primeAvg (fun p => g (t p)) N - primeAvg (fun p => P.eval (t p)) N) +
       (primeAvg (fun p => P.eval (t p)) N - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x))
      ((∫ x in (-1 : ℝ)..1, g x * stDensity x) - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x)
    have hb := abs_add_le
      (primeAvg (fun p => g (t p)) N - primeAvg (fun p => P.eval (t p)) N)
      (primeAvg (fun p => P.eval (t p)) N - ∫ x in (-1 : ℝ)..1, P.eval x * stDensity x)
    linarith
  linarith

-- ============================================================================
-- Section 4: Continuous trapezoid sandwiching for [a, b] ⊆ [-1, 1]
-- ============================================================================

private noncomputable def trapUp (a b δ x : ℝ) : ℝ :=
  min 1 (max 0 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ)))

private noncomputable def trapLo (a b δ x : ℝ) : ℝ :=
  if 2 * δ < b - a then
    min 1 (max 0 (min ((x - a) / δ) ((b - x) / δ)))
  else 0

private lemma continuous_trapUp (a b δ : ℝ) : Continuous (trapUp a b δ) := by
  unfold trapUp
  fun_prop

private lemma continuous_trapLo (a b δ : ℝ) : Continuous (trapLo a b δ) := by
  unfold trapLo
  split_ifs
  · fun_prop
  · exact continuous_const

private lemma trapUp_bounds {a b δ : ℝ} (x : ℝ) :
    0 ≤ trapUp a b δ x ∧ trapUp a b δ x ≤ 1 := by
  unfold trapUp
  constructor
  · exact le_min zero_le_one (le_max_left _ _)
  · exact min_le_left _ _

private lemma indicator_le_trapUp {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (if a ≤ x ∧ x ≤ b then (1 : ℝ) else 0) ≤ trapUp a b δ x := by
  split_ifs with hx
  · unfold trapUp
    refine le_min le_rfl (le_trans ?_ (le_max_right _ _))
    refine le_min ?_ ?_
    · rw [le_div_iff₀ hδ]; linarith [hx.1]
    · rw [le_div_iff₀ hδ]; linarith [hx.2]
  · exact (trapUp_bounds x).1

private lemma trapLo_bounds {a b δ : ℝ} (x : ℝ) :
    0 ≤ trapLo a b δ x ∧ trapLo a b δ x ≤ 1 := by
  unfold trapLo
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma trapLo_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    trapLo a b δ x ≤ (if a ≤ x ∧ x ≤ b then (1 : ℝ) else 0) := by
  split_ifs with hx
  · exact (trapLo_bounds x).2
  · unfold trapLo
    split_ifs with hwid
    · refine (min_le_right _ _).trans (max_le le_rfl ?_)
      by_cases hxa : x < a
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      · have hxb : b < x := by
          by_contra hle
          exact hx ⟨not_lt.mp hxa, not_lt.mp hle⟩
        exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact le_rfl

private lemma integral_trapUp_le {a b δ : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hδ : 0 < δ) :
    (∫ x in (-1 : ℝ)..1, trapUp a b δ x * stDensity x) ≤
      (∫ x in a..b, stDensity x) + 2 * δ := by
  have hint_all : ∀ u v : ℝ,
      IntervalIntegrable (fun x => trapUp a b δ x * stDensity x) MeasureTheory.volume u v :=
    fun u v => ((continuous_trapUp a b δ).mul continuous_stDensity).intervalIntegrable u v
  have hst_all : ∀ u v : ℝ, IntervalIntegrable stDensity MeasureTheory.volume u v :=
    fun u v => continuous_stDensity.intervalIntegrable u v
  have hsplit : (∫ x in (-1 : ℝ)..1, trapUp a b δ x * stDensity x) =
      (∫ x in (-1 : ℝ)..a, trapUp a b δ x * stDensity x) +
      (∫ x in a..b, trapUp a b δ x * stDensity x) +
      (∫ x in b..1, trapUp a b δ x * stDensity x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _)]
  rw [hsplit]
  have hmid : (∫ x in a..b, trapUp a b δ x * stDensity x) ≤ ∫ x in a..b, stDensity x := by
    refine intervalIntegral.integral_mono_on hab (hint_all a b) (hst_all a b) fun x _ => ?_
    have h1 : trapUp a b δ x ≤ 1 := (trapUp_bounds x).2
    have h2 : 0 ≤ stDensity x := stDensity_nonneg x
    nlinarith
  have hleft : (∫ x in (-1 : ℝ)..a, trapUp a b δ x * stDensity x) ≤ δ := by
    let u := max (-1 : ℝ) (a - δ)
    have h1u : (-1 : ℝ) ≤ u := le_max_left _ _
    have hua : u ≤ a := max_le ha (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-1) u) (hint_all u a)]
    have hzero : (∫ x in (-1 : ℝ)..u, trapUp a b δ x * stDensity x) = 0 := by
      by_cases hu : a - δ ≤ -1
      · have hu1 : u = -1 := max_eq_left hu
        rw [hu1, intervalIntegral.integral_same]
      · have hu2 : u = a - δ := max_eq_right (le_of_not_ge hu)
        trans (∫ _x in (-1 : ℝ)..u, (0 : ℝ))
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le h1u] at hx
          have hxa : x ≤ a - δ := hu2 ▸ hx.2
          have ht0 : trapUp a b δ x = 0 := by
            unfold trapUp
            have hle0 : (x - (a - δ)) / δ ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
            have hm : min ((x - (a - δ)) / δ) ((b + δ - x) / δ) ≤ 0 :=
              (min_le_left _ _).trans hle0
            rw [max_eq_left hm, min_eq_right zero_le_one]
          simp [ht0]
        · simp
    have htail : (∫ x in u..a, trapUp a b δ x * stDensity x) ≤ δ := by
      calc (∫ x in u..a, trapUp a b δ x * stDensity x)
          ≤ ∫ _x in u..a, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hua (hint_all u a)
              intervalIntegrable_const fun x _ => ?_
            calc trapUp a b δ x * stDensity x
                ≤ 1 * 1 := mul_le_mul (trapUp_bounds x).2 (stDensity_le_one x)
                  (stDensity_nonneg x) zero_le_one
              _ = 1 := one_mul 1
        _ = a - u := by simp
        _ ≤ δ := by linarith [le_max_right (-1 : ℝ) (a - δ)]
    linarith
  have hright : (∫ x in b..1, trapUp a b δ x * stDensity x) ≤ δ := by
    let v := min (1 : ℝ) (b + δ)
    have hbv : b ≤ v := le_min hb (by linarith)
    have hv1 : v ≤ 1 := min_le_left _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all b v) (hint_all v 1)]
    have hzero : (∫ x in v..1, trapUp a b δ x * stDensity x) = 0 := by
      by_cases hv : 1 ≤ b + δ
      · have hv_eq : v = 1 := min_eq_left hv
        rw [hv_eq, intervalIntegral.integral_same]
      · have hv_eq : v = b + δ := min_eq_right (le_of_not_ge hv)
        trans (∫ _x in v..1, (0 : ℝ))
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hv1] at hx
          have hxb : b + δ ≤ x := hv_eq ▸ hx.1
          have ht0 : trapUp a b δ x = 0 := by
            unfold trapUp
            have hle0 : (b + δ - x) / δ ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
            have hm : min ((x - (a - δ)) / δ) ((b + δ - x) / δ) ≤ 0 :=
              (min_le_right _ _).trans hle0
            rw [max_eq_left hm, min_eq_right zero_le_one]
          simp [ht0]
        · simp
    have hhead : (∫ x in b..v, trapUp a b δ x * stDensity x) ≤ δ := by
      calc (∫ x in b..v, trapUp a b δ x * stDensity x)
          ≤ ∫ _x in b..v, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hbv (hint_all b v)
              intervalIntegrable_const fun x _ => ?_
            calc trapUp a b δ x * stDensity x
                ≤ 1 * 1 := mul_le_mul (trapUp_bounds x).2 (stDensity_le_one x)
                  (stDensity_nonneg x) zero_le_one
              _ = 1 := one_mul 1
        _ = v - b := by simp
        _ ≤ δ := by linarith [min_le_right (1 : ℝ) (b + δ)]
    linarith
  linarith

private lemma integral_trapLo_ge {a b δ : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hδ : 0 < δ) :
    (∫ x in a..b, stDensity x) - 2 * δ ≤
      (∫ x in (-1 : ℝ)..1, trapLo a b δ x * stDensity x) := by
  have hint_all : ∀ u v : ℝ,
      IntervalIntegrable (fun x => trapLo a b δ x * stDensity x) MeasureTheory.volume u v :=
    fun u v => ((continuous_trapLo a b δ).mul continuous_stDensity).intervalIntegrable u v
  have hst_all : ∀ u v : ℝ, IntervalIntegrable stDensity MeasureTheory.volume u v :=
    fun u v => continuous_stDensity.intervalIntegrable u v
  by_cases hwid : 2 * δ < b - a
  · have ha1 : a ≤ a + δ := by linarith
    have hab1 : a + δ ≤ b - δ := by linarith
    have hb1 : b - δ ≤ b := by linarith
    have hlo_ge : (∫ x in (a + δ)..(b - δ), stDensity x) ≤
        (∫ x in (-1 : ℝ)..1, trapLo a b δ x * stDensity x) := by
      have hsplit : (∫ x in (-1 : ℝ)..1, trapLo a b δ x * stDensity x) =
          (∫ x in (-1 : ℝ)..(a + δ), trapLo a b δ x * stDensity x) +
          (∫ x in (a + δ)..(b - δ), trapLo a b δ x * stDensity x) +
          (∫ x in (b - δ)..1, trapLo a b δ x * stDensity x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _),
          intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _)]
      rw [hsplit]
      have hnonneg1 : 0 ≤ ∫ x in (-1 : ℝ)..(a + δ), trapLo a b δ x * stDensity x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ =>
          mul_nonneg (trapLo_bounds x).1 (stDensity_nonneg x)
      have hnonneg2 : 0 ≤ ∫ x in (b - δ)..1, trapLo a b δ x * stDensity x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ =>
          mul_nonneg (trapLo_bounds x).1 (stDensity_nonneg x)
      have hmid : (∫ x in (a + δ)..(b - δ), trapLo a b δ x * stDensity x) =
          ∫ x in (a + δ)..(b - δ), stDensity x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hab1] at hx
        have h1 : trapLo a b δ x = 1 := by
          unfold trapLo
          rw [if_pos hwid]
          have hge1 : 1 ≤ min ((x - a) / δ) ((b - x) / δ) := by
            refine le_min ?_ ?_
            · rw [le_div_iff₀ hδ]; linarith [hx.1]
            · rw [le_div_iff₀ hδ]; linarith [hx.2]
          rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
        simp [h1]
      linarith
    have hsplit_ab : (∫ x in a..b, stDensity x) =
        (∫ x in a..(a + δ), stDensity x) +
        (∫ x in (a + δ)..(b - δ), stDensity x) +
        (∫ x in (b - δ)..b, stDensity x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hst_all _ _) (hst_all _ _),
        intervalIntegral.integral_add_adjacent_intervals (hst_all _ _) (hst_all _ _)]
    have hleft : (∫ x in a..(a + δ), stDensity x) ≤ δ := by
      calc (∫ x in a..(a + δ), stDensity x)
          ≤ ∫ _x in a..(a + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on ha1 (hst_all _ _) intervalIntegrable_const
              fun x _ => stDensity_le_one x
        _ = δ := by simp
    have hright : (∫ x in (b - δ)..b, stDensity x) ≤ δ := by
      calc (∫ x in (b - δ)..b, stDensity x)
          ≤ ∫ _x in (b - δ)..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hb1 (hst_all _ _) intervalIntegrable_const
              fun x _ => stDensity_le_one x
        _ = δ := by simp
    linarith
  · have hsmall : (∫ x in a..b, stDensity x) ≤ 2 * δ := by
      calc (∫ x in a..b, stDensity x)
          ≤ ∫ _x in a..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hab (hst_all a b) intervalIntegrable_const
              fun x _ => stDensity_le_one x
        _ = b - a := by simp
        _ ≤ 2 * δ := not_lt.mp hwid
    have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, trapLo a b δ x * stDensity x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
        mul_nonneg (trapLo_bounds x).1 (stDensity_nonneg x)
    linarith

-- ============================================================================
-- Section 5: Clean non-strengthening split (H1: Hasse bound, H2: U_k moments)
-- ============================================================================

/-- Hasse's bound for integral short Weierstrass curves `y² = x³ + A x + B`: for every prime
`p ≥ 5` not dividing the discriminant `4 A³ + 27 B²`, the normalized cubic Legendre character
sum lies in `[-1, 1]`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p → ¬ p ∣ (4 * A ^ 3 + 27 * B ^ 2).natAbs →
      |(-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
        (2 * Real.sqrt (p : ℝ))| ≤ 1

/-- Symmetric-power Chebyshev `U_k` moment vanishing (Weyl / Serre criterion): for every non-CM
integral short Weierstrass curve and every `k ≥ 1`, the prime averages of
`(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (t_p)` converge to `0`. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ∉ cmJInvariants →
    ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun N : ℕ =>
          (∑ p ∈ Nat.primesBelow N,
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval
              (if hp : p.Prime then
                (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
                  (2 * Real.sqrt (p : ℝ))
              else 0)) / ((Nat.primesBelow N).card : ℝ))
        atTop (nhds 0)

-- ============================================================================
-- Section 6: Main assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_SatoTateConjecture_satoTate_conjecture_R2.H2 := by
  intro hHasse hMoments A B hdisc hnonCM a b ha hab hb
  have hmeas : satoTateMeasure a b = ∫ x in a..b, stDensity x := by
    rw [satoTateMeasure_eq_satoTateIntegral a b ha hab hb, satoTateIntegral,
      ← intervalIntegral.integral_const_mul]
    rfl
  rw [hmeas]
  let P₀ : ℕ := max 5 ((4 * A ^ 3 + 27 * B ^ 2).natAbs + 1)
  have hbound : ∀ p : ℕ, p.Prime → P₀ ≤ p → |normTrace A B p| ≤ 1 := by
    intro p hp hp0
    have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hp0
    have hndvd : ¬ p ∣ (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
      intro hdvd
      have hpos : 0 < (4 * A ^ 3 + 27 * B ^ 2).natAbs := Int.natAbs_pos.mpr hdisc
      have hle : p ≤ (4 * A ^ 3 + 27 * B ^ 2).natAbs := Nat.le_of_dvd hpos hdvd
      have hgt : (4 * A ^ 3 + 27 * B ^ 2).natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp0
      omega
    simpa [normTrace, hp] using hHasse A B hdisc p hp hp5 hndvd
  have hU : ∀ k : ℕ, 1 ≤ k →
      Tendsto (primeAvg (fun p => (chebU k).eval (normTrace A B p))) atTop (nhds 0) := by
    intro k hk
    change Tendsto (fun N : ℕ => primeAvg (fun p => (chebU k).eval (normTrace A B p)) N) atTop (nhds 0)
    simpa [primeAvg, normTrace, chebU_eq_U k] using hMoments A B hdisc hnonCM k hk
  have hfreq_eq : ∀ N : ℕ,
      (((Nat.primesBelow N).filter fun p : ℕ =>
        let t : ℝ := if hp : p.Prime then
          (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
            (2 * √(p : ℝ))
        else 0
        a ≤ t ∧ t ≤ b).card : ℝ) / ((Nat.primesBelow N).card : ℝ) =
      primeAvg (fun p => if a ≤ normTrace A B p ∧ normTrace A B p ≤ b then 1 else 0) N := by
    intro N
    unfold primeAvg normTrace
    congr 1
    rw [Finset.sum_boole]
  simp_rw [hfreq_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hLo_lim := tendsto_primeAvg_continuous hbound hU (trapLo a b δ)
    (continuous_trapLo a b δ).continuousOn
  have hUp_lim := tendsto_primeAvg_continuous hbound hU (trapUp a b δ)
    (continuous_trapUp a b δ).continuousOn
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hLo_lim) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hUp_lim) (ε / 2) (by positivity)
  have hIntLo := integral_trapLo_ge ha hab hb hδ
  have hIntUp := integral_trapUp_le ha hab hb hδ
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hmonoLo : primeAvg (fun p => trapLo a b δ (normTrace A B p)) N ≤
      primeAvg (fun p => if a ≤ normTrace A B p ∧ normTrace A B p ≤ b then 1 else 0) N :=
    primeAvg_mono (fun p => trapLo_le_indicator hδ (normTrace A B p)) N
  have hmonoUp : primeAvg (fun p => if a ≤ normTrace A B p ∧ normTrace A B p ≤ b then 1 else 0) N ≤
      primeAvg (fun p => trapUp a b δ (normTrace A B p)) N :=
    primeAvg_mono (fun p => indicator_le_trapUp hδ (normTrace A B p)) N
  have hlo_bound : (∫ x in a..b, stDensity x) - ε <
      primeAvg (fun p => if a ≤ normTrace A B p ∧ normTrace A B p ≤ b then 1 else 0) N := by
    have h1' := (abs_lt.mp h1).1
    dsimp [δ] at hIntLo
    linarith
  have hup_bound : primeAvg (fun p => if a ≤ normTrace A B p ∧ normTrace A B p ≤ b then 1 else 0) N <
      (∫ x in a..b, stDensity x) + ε := by
    have h2' := (abs_lt.mp h2).2
    dsimp [δ] at hIntUp
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1
