import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Primrec Encodable

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

private noncomputable abbrev P := polynomialOfCoefficients

-- Multiplication by z modulo z² - t*z + 1 in the basis 1, z.
private def advance {R : Type} [Ring R] (t : R) (v : R × R) : R × R :=
  (-v.2, v.1 + t * v.2)

private def remList {R : Type} [Ring R] (c : ℤ → R) (t : R) (a : List ℤ) : R × R :=
  a.foldr (fun k v => let w := advance t v; (c k + w.1, w.2)) (0, 0)

private def remPow {R : Type} [Ring R] (t : R) (n : ℕ) : R × R :=
  Nat.rec (1, 0) (fun _ v => advance t v) n

private def periodic {R : Type} [Ring R] (t : R) (n : ℕ) : R :=
  let v := remPow t n
  (v.1 - 1) * (v.1 - 1) + v.2 * v.2

private theorem map_remList {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (c : ℤ → R) (t : R) (a : List ℤ) :
    (f (remList c t a).1, f (remList c t a).2) = remList (f ∘ c) (f t) a := by
  induction a with
  | nil => simp [remList]
  | cons k a ih =>
    simp only [remList, List.foldr_cons, advance, map_add, map_neg, map_mul, Function.comp_apply]
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [remList, advance, Function.comp_apply] at h₁ h₂
    rw [h₁, h₂]

private theorem map_remPow {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (t : R) (n : ℕ) :
    (f (remPow t n).1, f (remPow t n).2) = remPow (f t) n := by
  induction n with
  | zero => simp [remPow]
  | succ n ih =>
    change (f (advance t (remPow t n)).1, f (advance t (remPow t n)).2) =
      advance (f t) (remPow (f t) n)
    rw [← ih]
    simp [advance]

private theorem map_periodic {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (t : R) (n : ℕ) : f (periodic t n) = periodic (f t) n := by
  have h₁ := congrArg Prod.fst (map_remPow f t n)
  have h₂ := congrArg Prod.snd (map_remPow f t n)
  dsimp only at h₁ h₂
  simp only [periodic, map_add, map_mul, map_sub, map_one, h₁, h₂]

private theorem list_spec {z : ℂ} {t : ℝ} (hz : z * z = (t : ℂ) * z - 1)
    (a : List ℤ) :
    (P a).eval₂ (Int.castRingHom ℂ) z =
      ((remList (Int.castRingHom ℝ) t a).1 : ℂ) +
        ((remList (Int.castRingHom ℝ) t a).2 : ℂ) * z := by
  induction a with
  | nil => simp [P, polynomialOfCoefficients, remList]
  | cons k a ih =>
    change (C k + X * P a).eval₂ _ z = _
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, ih]
    let v := remList (Int.castRingHom ℝ) t a
    change (k : ℂ) + z * ((v.1 : ℂ) + (v.2 : ℂ) * z) =
      (((k : ℝ) + -v.2 : ℝ) : ℂ) + ((v.1 + t * v.2 : ℝ) : ℂ) * z
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination (v.2 : ℂ) * hz

private theorem pow_spec {z : ℂ} {t : ℝ} (hz : z * z = (t : ℂ) * z - 1) (n : ℕ) :
    z ^ n = ((remPow t n).1 : ℂ) + ((remPow t n).2 : ℂ) * z := by
  induction n with
  | zero => simp [remPow]
  | succ n ih =>
    rw [pow_succ, ih]
    change _ = ((advance t (remPow t n)).1 : ℂ) + ((advance t (remPow t n)).2 : ℂ) * z
    simp only [advance, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination ((remPow t n).2 : ℂ) * hz

private theorem affine_eq {z : ℂ} (hi : z.im ≠ 0) (u v : ℝ) :
    (u : ℂ) + (v : ℂ) * z = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at h'
    have hv := (mul_eq_zero.mp h').resolve_right hi
    exact ⟨by simpa [hv] using h, hv⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem pow_iff {z : ℂ} {t : ℝ} (hi : z.im ≠ 0)
    (hz : z * z = (t : ℂ) * z - 1) (n : ℕ) :
    z ^ n = 1 ↔ periodic t n = 0 := by
  rw [pow_spec hz]
  have he : (((remPow t n).1 : ℂ) + ((remPow t n).2 : ℂ) * z = 1) ↔
      (((remPow t n).1 - 1 : ℝ) : ℂ) + ((remPow t n).2 : ℂ) * z = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_add_eq_add_sub, sub_eq_zero]
  rw [he, affine_eq hi]
  dsimp [periodic]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]
  · intro h
    have h₁ : ((remPow t n).1 - 1) * ((remPow t n).1 - 1) = 0 := by
      nlinarith [sq_nonneg ((remPow t n).1 - 1), sq_nonneg (remPow t n).2]
    have h₂ : (remPow t n).2 * (remPow t n).2 = 0 := by
      nlinarith [sq_nonneg ((remPow t n).1 - 1), sq_nonneg (remPow t n).2]
    exact ⟨(mul_eq_zero.mp h₁).elim id id, (mul_eq_zero.mp h₂).elim id id⟩

private theorem unit_trace {z : ℂ} (hn : ‖z‖ = 1) (hi : z.im ≠ 0) :
    -(2 : ℝ) < 2 * z.re ∧ 2 * z.re < 2 ∧
      z * z = ((2 * z.re : ℝ) : ℂ) * z - 1 := by
  have hs := Complex.sq_norm z
  rw [hn, Complex.normSq_apply] at hs
  have hp : 0 < z.im * z.im := mul_self_pos.mpr hi
  have hr : z.re * z.re < 1 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (z.re + 1)], by nlinarith [sq_nonneg (z.re - 1)], ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re]
    nlinarith
  · simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.one_im, sub_zero]
    ring

private theorem exists_unit_trace {t : ℝ} (hl : -2 < t) (hu : t < 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.im ≠ 0 ∧ z * z = (t : ℂ) * z - 1 := by
  have hpos : 0 < 1 - (t / 2) ^ 2 := by nlinarith [mul_pos (by linarith : 0 < t + 2) (by linarith : 0 < 2 - t)]
  let z : ℂ := ⟨t / 2, Real.sqrt (1 - (t / 2) ^ 2)⟩
  have hsq := Real.sq_sqrt hpos.le
  have hi : z.im ≠ 0 := (Real.sqrt_pos_of_pos hpos).ne'
  have hn : ‖z‖ = 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    change ‖z‖ ^ 2 = (t / 2) * (t / 2) +
      Real.sqrt (1 - (t / 2) ^ 2) * Real.sqrt (1 - (t / 2) ^ 2) at h
    nlinarith [norm_nonneg z]
  obtain ⟨_, _, hz⟩ := unit_trace hn hi
  have ht : 2 * z.re = t := by change 2 * (t / 2) = t; ring
  exact ⟨z, hn, hi, by simpa only [ht] using hz⟩

private noncomputable def period (a : List ℤ) : ℕ := (2 * (P a).natDegree + 1).factorial

private def traceRoot (a : List ℤ) : Prop :=
  ∃ t : ℝ, -2 < t ∧ t < 2 ∧ remList (Int.castRingHom ℝ) t a = (0, 0) ∧
    periodic t (period a) ≠ 0

private theorem trace_iff (a : List ℤ) : traceRoot a ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ (P a).eval₂ (Int.castRingHom ℂ) z = 0 ∧
      z ^ period a ≠ 1 := by
  constructor
  · rintro ⟨t, hl, hu, hroot, hn⟩
    obtain ⟨z, hz, hi, ht⟩ := exists_unit_trace hl hu
    exact ⟨z, hz, by rw [list_spec ht, hroot]; simp, (pow_iff hi ht _).not.mpr hn⟩
  · rintro ⟨z, hz, hp, hn⟩
    by_cases hi : z.im = 0
    · have hnorm := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hi, zero_mul, add_zero] at hnorm
      have hre : z.re = 1 ∨ z.re = -1 := by
        apply eq_or_eq_neg_of_sq_eq_sq z.re 1
        nlinarith
      rcases hre with h | h
      · have he : z = 1 := Complex.ext h hi
        simp [he] at hn
      · have he : z = -1 := Complex.ext h (by simpa using hi)
        by_cases hd : (P a).natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hd, he, eval₂_C] at hp
          change ((P a).coeff 0 : ℂ) = 0 at hp
          have hc : (P a).coeff 0 = 0 := by exact_mod_cast hp
          refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
          · have hP : P a = 0 := (eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, C_0])
            apply Prod.ext
            all_goals
              have hp' := list_spec (z := Complex.I) (t := 0) (by simp [Complex.I_mul_I]) a
              simp only [hP, eval₂_zero] at hp'
              have hz' := (affine_eq (z := Complex.I) (by simp) _ _).mp hp'.symm
            · exact hz'.1
            · exact hz'.2
          · intro hper
            have hI := (pow_iff (z := Complex.I) (t := 0)
              (by simp) (by simp [Complex.I_mul_I]) (period a)).2 hper
            have hI' : Complex.I = 1 := by simpa [period, hd] using hI
            have him := congrArg Complex.im hI'
            simp at him
        · have hdv : 2 ∣ period a := Nat.dvd_factorial (by decide +kernel) (by omega)
          obtain ⟨k, hk⟩ := hdv
          rw [he, hk, pow_mul] at hn
          norm_num at hn
    · obtain ⟨hl, hu, ht⟩ := unit_trace hz hi
      refine ⟨2 * z.re, hl, hu, ?_, (pow_iff hi ht _).not.mp hn⟩
      rw [list_spec ht, affine_eq hi] at hp
      exact Prod.ext hp.1 hp.2


private abbrev ZQ := algebraMap ℤ ℚ
private abbrev ZR := algebraMap ℤ ℝ

private theorem clear (p : Polynomial ℚ) :
    ∃ (q : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ q.map ZQ = C (d : ℚ) * p := by
  obtain ⟨d, hd, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, d,
    mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  exact h

private theorem eval_map_rat (p : Polynomial ℤ) (t : ℝ) :
    aeval t (p.map ZQ) = aeval t p := by
  rw [aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]

private theorem scale_div {p g : Polynomial ℤ} (h : g.map ZQ ∣ p.map ZQ) :
    ∃ (q : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ C d * p = g * q := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, d, hd, hq⟩ := clear w
  refine ⟨q, d, hd, (map_injective ZQ (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))) ?_⟩
  simp only [Polynomial.map_mul, map_C, hq, hw]
  change C (d : ℚ) * (g.map ZQ * w) = g.map ZQ * (C (d : ℚ) * w)
  ring

private theorem scale_bezout {g e : Polynomial ℤ} (h : IsCoprime (g.map ZQ) (e.map ZQ)) :
    ∃ (u v : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ u * g + v * e = C d := by
  obtain ⟨u', v', h⟩ := h
  obtain ⟨u, d, hd, hu⟩ := clear u'
  obtain ⟨v, f, hf, hv⟩ := clear v'
  refine ⟨C f * u, C d * v, d * f, mul_ne_zero hd hf,
    (map_injective ZQ (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))) ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hu, hv, map_mul]
  change C (f : ℚ) * (C (d : ℚ) * u') * g.map ZQ +
    C (d : ℚ) * (C (f : ℚ) * v') * e.map ZQ = C (d : ℚ) * C (f : ℚ)
  linear_combination C (d : ℚ) * C (f : ℚ) * h

private theorem eval_rat_real (p : Polynomial ℤ) (s : ℚ) :
    ((p.eval₂ ZQ s : ℚ) : ℝ) = (p.map ZR).eval (s : ℝ) := by
  change algebraMap ℚ ℝ (p.eval₂ ZQ s) = _
  rw [hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ, eval₂_eq_eval_map]
  rfl

private theorem rat_signs {p : Polynomial ℤ} {t : ℝ}
    (hl : -2 < t) (hu : t < 2) (ht : aeval t p = 0)
    (hd : aeval t p.derivative ≠ 0) :
    ∃ l r : ℚ, -2 < l ∧ l < r ∧ r < 2 ∧ p.eval₂ ZQ l * p.eval₂ ZQ r < 0 := by
  let f := p.map ZR
  have hz : f.eval t = 0 := by simpa only [f, aeval_def, eval₂_eq_eval_map] using ht
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hz
  have hd' : f.derivative.eval t ≠ 0 := by
    simpa only [f, derivative_map, aeval_def, eval₂_eq_eval_map] using hd
  have hq0 : q.eval t ≠ 0 := by
    rw [hq, derivative_mul] at hd'
    simpa using hd'
  have hev : ∀ᶠ x in nhds t, 0 < q.eval x * q.eval t := by
    apply ((q.continuous.mul continuous_const).continuousAt.eventually
      (p := fun w : ℝ => 0 < w))
    exact eventually_gt_nhds (mul_self_pos.mpr hq0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨l, hll, hlt⟩ := exists_rat_btwn
    (show max (-2 : ℝ) (t - δ) < t by exact max_lt hl (by linarith))
  obtain ⟨r, htr, hrr⟩ := exists_rat_btwn
    (show t < min (2 : ℝ) (t + δ) by exact lt_min hu (by linarith))
  have hleft := hball (show dist (l : ℝ) t < δ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [lt_of_le_of_lt (le_max_right (-2) _) hll], by linarith⟩)
  have hright := hball (show dist (r : ℝ) t < δ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hrr.trans_le (min_le_right 2 _)]⟩)
  have hsign : 0 < q.eval (l : ℝ) * q.eval (r : ℝ) := by
    rcases mul_pos_iff.mp hleft with h | h
    · exact mul_pos h.1 ((mul_pos_iff.mp hright).resolve_right (fun hh => hh.2.not_gt h.2)).1
    · exact mul_pos_of_neg_of_neg h.1
        ((mul_pos_iff.mp hright).resolve_left (fun hh => hh.2.not_gt h.2)).1
  have hprod : f.eval (l : ℝ) * f.eval (r : ℝ) < 0 := by
    simp only [hq, eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr htr)) hsign
  refine ⟨l, r, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (le_max_left (-2 : ℝ) (t - δ)).trans_lt hll
  · exact_mod_cast hlt.trans htr
  · exact_mod_cast hrr.trans_le (min_le_left (2 : ℝ) (t + δ))
  · have hcast : ((p.eval₂ ZQ l : ℚ) : ℝ) * ((p.eval₂ ZQ r : ℚ) : ℝ) < 0 := by
      rw [eval_rat_real, eval_rat_real]
      exact hprod
    exact_mod_cast hcast

private def Certified (A B E : Polynomial ℤ) : Prop :=
  ∃ (g q₁ q₂ u v : Polynomial ℤ) (d₁ d₂ d₃ : ℤ) (l r : ℚ),
    d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₃ ≠ 0 ∧
      C d₁ * A = g * q₁ ∧ C d₂ * B = g * q₂ ∧ u * g + v * E = C d₃ ∧
      -2 < l ∧ l < r ∧ r < 2 ∧ g.eval₂ ZQ l * g.eval₂ ZQ r < 0

private theorem certified_iff (A B E : Polynomial ℤ) : Certified A B E ↔
    ∃ t : ℝ, -2 < t ∧ t < 2 ∧ aeval t A = 0 ∧ aeval t B = 0 ∧ aeval t E ≠ 0 := by
  constructor
  · rintro ⟨g, q₁, q₂, u, v, d₁, d₂, d₃, l, r, hd₁, hd₂, hd₃, h₁, h₂, h₃, hl, hlr, hr, hs⟩
    let f := g.map ZR
    have hl' : (-2 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hr' : (r : ℝ) < (2 : ℝ) := by exact_mod_cast hr
    have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr.le
    have hs' : f.eval (l : ℝ) * f.eval (r : ℝ) < 0 := by
      change (g.map ZR).eval (l : ℝ) * (g.map ZR).eval (r : ℝ) < 0
      rw [← eval_rat_real, ← eval_rat_real]
      exact_mod_cast hs
    obtain ⟨t, ht, htz⟩ : ∃ t ∈ Set.Icc (l : ℝ) (r : ℝ), f.eval t = 0 := by
      rcases mul_neg_iff.mp hs' with h | h
      · exact intermediate_value_Icc' hlr' f.continuous.continuousOn ⟨h.2.le, h.1.le⟩
      · exact intermediate_value_Icc hlr' f.continuous.continuousOn ⟨h.1.le, h.2.le⟩
    have hg : aeval t g = 0 := by simpa only [aeval_def, eval₂_eq_eval_map, f] using htz
    have h₁' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₁
    have h₂' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₂
    have h₃' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₃
    simp only [map_add, map_mul, aeval_C, hg, zero_mul, mul_zero, zero_add] at h₁' h₂' h₃'
    refine ⟨t, hl'.trans_le ht.1, ht.2.trans_lt hr', ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp h₁').resolve_left (by change (d₁ : ℝ) ≠ 0; exact_mod_cast hd₁)
    · exact (mul_eq_zero.mp h₂').resolve_left (by change (d₂ : ℝ) ≠ 0; exact_mod_cast hd₂)
    · intro he
      rw [he, mul_zero] at h₃'
      change (0 : ℝ) = (d₃ : ℝ) at h₃'
      exact hd₃ (by exact_mod_cast h₃'.symm)
  · rintro ⟨t, hl, hu, hA, hB, hE⟩
    suffices key : ∀ s : ℝ, -2 < s → s < 2 → IsIntegral ℚ s →
        aeval s A = 0 → aeval s B = 0 → aeval s E ≠ 0 → Certified A B E by
      by_cases ha : A = 0
      · by_cases hb : B = 0
        · have hev : ∀ᶠ x in nhds t, aeval x E ≠ 0 := by
            have hcont : Continuous (fun x : ℝ => aeval x E) := by
              simpa only [aeval_def, eval₂_eq_eval_map] using (E.map ZR).continuous
            exact hcont.continuousAt.eventually (IsOpen.eventually_mem isOpen_ne hE)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
          obtain ⟨s, hts, hs⟩ := exists_rat_btwn (lt_min hu (lt_add_of_pos_right t hδ))
          refine key s (hl.trans hts) (hs.trans_le (min_le_left _ _))
            (isIntegral_algebraMap (R := ℚ) (A := ℝ)) (by simp [ha]) (by simp [hb]) ?_
          apply hball
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
          linarith [hs.trans_le (min_le_right (2 : ℝ) (t + δ))]
        · exact key t hl hu
            (isAlgebraic_iff_isIntegral.mp ⟨B.map ZQ, (Polynomial.map_ne_zero_iff Int.cast_injective).2 hb, (eval_map_rat B t).trans hB⟩) hA hB hE
      · exact key t hl hu
          (isAlgebraic_iff_isIntegral.mp ⟨A.map ZQ, (Polynomial.map_ne_zero_iff Int.cast_injective).2 ha, (eval_map_rat A t).trans hA⟩) hA hB hE
    intro s hls hus hs hsA hsB hsE
    obtain ⟨g, d, hd, hg⟩ := clear (minpoly ℚ s)
    have hu : IsUnit (C (d : ℚ)) := isUnit_C.2 (isUnit_iff_ne_zero.mpr (by exact_mod_cast hd))
    have hgi : Irreducible (g.map ZQ) := by
      rw [hg, irreducible_isUnit_mul hu]
      exact minpoly.irreducible hs
    have hgz : aeval s g = 0 := by
      rw [← eval_map_rat, hg, map_mul, minpoly.aeval, mul_zero]
    have hgd : aeval s g.derivative ≠ 0 := by
      rw [← eval_map_rat, ← derivative_map]
      exact hgi.separable.aeval_derivative_ne_zero ((eval_map_rat g s).trans hgz)
    obtain ⟨l, r, hlr⟩ := rat_signs hls hus hgz hgd
    have hdvd (p : Polynomial ℤ) (hp : aeval s p = 0) : g.map ZQ ∣ p.map ZQ := by
      rw [hg]
      simpa only [one_mul] using
        mul_dvd_mul (hu.dvd : C (d : ℚ) ∣ 1) (minpoly.dvd ℚ s ((eval_map_rat p s).trans hp))
    obtain ⟨q₁, d₁, hd₁, h₁⟩ := scale_div (hdvd A hsA)
    obtain ⟨q₂, d₂, hd₂, h₂⟩ := scale_div (hdvd B hsB)
    have hc : IsCoprime (g.map ZQ) (E.map ZQ) := by
      refine (hgi.isCoprime_or_dvd _).resolve_right ?_
      rintro ⟨q, hq⟩
      apply hsE
      rw [← eval_map_rat, hq, map_mul, eval_map_rat, hgz, zero_mul]
    obtain ⟨u, v, d₃, hd₃, h₃⟩ := scale_bezout hc
    exact ⟨g, q₁, q₂, u, v, d₁, d₂, d₃, l, r, hd₁, hd₂, hd₃, h₁, h₂, h₃, hlr⟩

private def sizedEval (a : List ℤ) (x d : ℤ) : ℤ × ℤ :=
  a.foldr (fun c v => (c * (d * v.2) + x * v.1, d * v.2)) (0, 1)

private theorem sizedEval_spec (a : List ℤ) (x d : ℤ) (hd : d ≠ 0) :
    ((sizedEval a x d).1 : ℚ) = (d : ℚ) ^ a.length * (P a).eval₂ ZQ ((x : ℚ) / d) ∧
      ((sizedEval a x d).2 : ℚ) = (d : ℚ) ^ a.length := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  induction a with
  | nil => simp [sizedEval, P, polynomialOfCoefficients]
  | cons c a ih =>
    change ((c * (d * (sizedEval a x d).2) + x * (sizedEval a x d).1 : ℤ) : ℚ) =
        (d : ℚ) ^ (a.length + 1) * (C c + X * P a).eval₂ ZQ ((x : ℚ) / d) ∧
      ((d * (sizedEval a x d).2 : ℤ) : ℚ) = (d : ℚ) ^ (a.length + 1)
    simp only [Int.cast_add, Int.cast_mul, ih.1, ih.2, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_X, pow_succ]
    constructor
    · change (c : ℚ) * ((d : ℚ) * (d : ℚ) ^ a.length) +
          (x : ℚ) * ((d : ℚ) ^ a.length * (P a).eval₂ ZQ ((x : ℚ) / d)) =
        (d : ℚ) ^ a.length * (d : ℚ) *
          ((c : ℚ) + ((x : ℚ) / d) * (P a).eval₂ ZQ ((x : ℚ) / d))
      field_simp
    · ring

private theorem eval_one_den (a : List ℤ) (x : ℤ) : (sizedEval a x 1).1 = (P a).eval x := by
  have h := (sizedEval_spec a x 1 (by decide)).1
  change ((sizedEval a x 1).1 : ℚ) = (1 : ℚ) ^ a.length * (P a).eval₂ ZQ (ZQ x / 1) at h
  rw [div_one, eval₂_at_apply, one_pow, one_mul] at h
  change ((sizedEval a x 1).1 : ℚ) = (Int.cast ((P a).eval x) : ℚ) at h
  exact_mod_cast h

private abbrev pols := List (List ℤ)
private abbrev Input := List ℤ × (pols × List ℤ)

private def gList (b : Input) := b.2.1.getD 0 []
private def qList (b : Input) := b.2.1.getD 1 []
private def rList (b : Input) := b.2.1.getD 2 []
private def uList (b : Input) := b.2.1.getD 3 []
private def vList (b : Input) := b.2.1.getD 4 []
private def val (b : Input) (i : ℕ) := b.2.2.getD i 0

private def periodList (a : List ℤ) : ℕ :=
  (2 * Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length + 1).factorial

private theorem periodList_eq (a : List ℤ) : periodList a = period a := by
  have hc := OMA.R_mo_50022_R1_H2_R1.coeff_list a
  have hd : (P a).natDegree ≤ a.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hc, List.getD_eq_default _ _ hi.le]
  suffices Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length = (P a).natDegree by
    simp only [periodList, period, this]
  apply le_antisymm
  · by_contra! h
    have hn := Nat.findGreatest_of_ne_zero (P := fun i => a.getD i 0 ≠ 0) (n := a.length) rfl
      (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h))
    exact hn (by rw [← hc]; exact coeff_eq_zero_of_natDegree_lt h)
  · by_cases hp : P a = 0
    · simp [hp]
    · apply Nat.le_findGreatest hd
      rw [← hc, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp

private def count (b : Input) : ℕ :=
  b.1.length + 2 * periodList b.1 +
    (gList b).length + (qList b).length + (rList b).length +
    (uList b).length + (vList b).length + 1

private def identities (b : Input) (i : ℕ) : Prop :=
  let x : ℤ := i
  let a := remList id x b.1
  let g := (sizedEval (gList b) x 1).1
  val b 0 * a.1 = g * (sizedEval (qList b) x 1).1 ∧
  val b 1 * a.2 = g * (sizedEval (rList b) x 1).1 ∧
  (sizedEval (uList b) x 1).1 * g +
    (sizedEval (vList b) x 1).1 * periodic x (periodList b.1) = val b 2

private instance (b : Input) (i : ℕ) : Decidable (identities b i) := by
  unfold identities
  infer_instance

private def trial (b : Input) : Prop :=
  val b 0 ≠ 0 ∧ val b 1 ≠ 0 ∧ val b 2 ≠ 0 ∧
  0 < val b 4 ∧ 0 < val b 6 ∧
  -2 * val b 4 < val b 3 ∧ val b 3 * val b 6 < val b 5 * val b 4 ∧ val b 5 < 2 * val b 6 ∧
  (sizedEval (gList b) (val b 3) (val b 4)).1 *
    (sizedEval (gList b) (val b 5) (val b 6)).1 < 0 ∧
  ∀ i < count b, identities b i

private theorem degree_list_le (a : List ℤ) : (P a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hk.le]

private theorem repr (p : Polynomial ℤ) : ∃ a : List ℤ, P a = p := by
  refine ⟨(List.range (p.natDegree + 1)).map p.coeff, ?_⟩
  ext i
  rw [OMA.R_mo_50022_R1_H2_R1.coeff_list]
  by_cases hi : i < p.natDegree + 1
  · simp [hi]
  · have hge : p.natDegree + 1 ≤ i := by omega
    rw [List.getD_eq_default _ _ (by simpa using hge)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable abbrev tracePolys (a : List ℤ) := remList C (X : Polynomial ℤ) a
private noncomputable abbrev periodPoly (a : List ℤ) := periodic (X : Polynomial ℤ) (period a)

private theorem advance_deg {v : Polynomial ℤ × Polynomial ℤ} {n : ℕ}
    (h₁ : v.1.natDegree ≤ n) (h₂ : v.2.natDegree ≤ n) :
    (advance X v).1.natDegree ≤ n + 1 ∧ (advance X v).2.natDegree ≤ n + 1 := by
  constructor
  · simp only [advance, natDegree_neg]
    omega
  · apply natDegree_add_le_of_degree_le (h₁.trans (Nat.le_succ _))
    exact (natDegree_mul_le_of_le natDegree_X_le h₂).trans (by omega)

private theorem trace_deg (a : List ℤ) :
    (tracePolys a).1.natDegree ≤ a.length ∧ (tracePolys a).2.natDegree ≤ a.length := by
  induction a with
  | nil => simp [remList]
  | cons c a ih =>
    obtain ⟨h₁, h₂⟩ := advance_deg ih.1 ih.2
    change (C c + (advance X (tracePolys a)).1).natDegree ≤ a.length + 1 ∧
      (advance X (tracePolys a)).2.natDegree ≤ a.length + 1
    simpa only [natDegree_C_add] using And.intro h₁ h₂

private theorem power_deg (n : ℕ) :
    (remPow (X : Polynomial ℤ) n).1.natDegree ≤ n ∧
    (remPow (X : Polynomial ℤ) n).2.natDegree ≤ n := by
  induction n with
  | zero => simp [remPow]
  | succ n ih => exact advance_deg ih.1 ih.2

private theorem period_deg (a : List ℤ) : (periodPoly a).natDegree ≤ 2 * period a := by
  have h := power_deg (period a)
  apply natDegree_add_le_of_degree_le
  · have hd : ((remPow (X : Polynomial ℤ) (period a)).1 - 1).natDegree ≤ period a := by
      rw [← C_1, natDegree_sub_C]
      exact h.1
    exact (natDegree_mul_le_of_le hd hd).trans (by omega)
  · exact (natDegree_mul_le_of_le h.2 h.2).trans (by omega)

-- The sample count exceeds both degrees in each polynomial identity.
private theorem check_polys {p q : Polynomial ℤ} {n : ℕ}
    (hp : p.natDegree < n) (hq : q.natDegree < n) :
    (∀ i : ℕ, i < n → p.eval (i : ℤ) = q.eval (i : ℤ)) ↔ p = q := by
  constructor
  · intro h
    apply eq_of_natDegree_lt_card_of_eval_eq p q
      (ι := Fin n) (f := fun i => (i.val : ℤ))
    · intro i j he
      apply Fin.ext
      exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) from he)
    · exact fun i => h i i.isLt
    · simpa using max_lt hp hq
  · rintro rfl i _
    rfl

set_option maxHeartbeats 800000 in
private theorem identities_iff (b : Input) :
    (∀ i < count b, identities b i) ↔
    C (val b 0) * (tracePolys b.1).1 = P (gList b) * P (qList b) ∧
    C (val b 1) * (tracePolys b.1).2 = P (gList b) * P (rList b) ∧
    P (uList b) * P (gList b) + P (vList b) * periodPoly b.1 = C (val b 2) := by
  have hp := trace_deg b.1
  have hE := period_deg b.1
  have hg := degree_list_le (gList b)
  have hq := degree_list_le (qList b)
  have hr := degree_list_le (rList b)
  have hu := degree_list_le (uList b)
  have hv := degree_list_le (vList b)
  have hb (i : ℕ) : identities b i ↔
      (C (val b 0) * (tracePolys b.1).1).eval (i : ℤ) = (P (gList b) * P (qList b)).eval (i : ℤ) ∧
      (C (val b 1) * (tracePolys b.1).2).eval (i : ℤ) = (P (gList b) * P (rList b)).eval (i : ℤ) ∧
      (P (uList b) * P (gList b) + P (vList b) * periodPoly b.1).eval (i : ℤ) = (C (val b 2)).eval (i : ℤ) := by
    have h₁ := congrArg Prod.fst (map_remList (evalRingHom (i : ℤ)) C X b.1)
    have h₂ := congrArg Prod.snd (map_remList (evalRingHom (i : ℤ)) C X b.1)
    have h₃ := map_periodic (evalRingHom (i : ℤ)) X (period b.1)
    simp only [coe_evalRingHom, eval_X, eval_C, Function.comp_def] at h₁ h₂ h₃
    simp only [identities, eval_one_den, periodList_eq, eval_mul, eval_C, eval_add, h₁, h₂, h₃]
    rfl
  have ha : b.1.length < count b := by unfold count; omega
  have hb₁ : (gList b).length + (qList b).length < count b := by unfold count; omega
  have hb₂ : (gList b).length + (rList b).length < count b := by unfold count; omega
  have hb₃ : max ((uList b).length + (gList b).length)
      ((vList b).length + 2 * period b.1) < count b := by
    rw [max_lt_iff]
    simp only [count, periodList_eq]
    omega
  have hc : 0 < count b := by unfold count; omega
  have h₁ := check_polys
    ((natDegree_C_mul_le (val b 0) (tracePolys b.1).1).trans_lt (hp.1.trans_lt ha))
    ((natDegree_mul_le_of_le hg hq).trans_lt hb₁)
  have h₂ := check_polys
    ((natDegree_C_mul_le (val b 1) (tracePolys b.1).2).trans_lt (hp.2.trans_lt ha))
    ((natDegree_mul_le_of_le hg hr).trans_lt hb₂)
  have h₃ := check_polys (q := C (val b 2))
    ((natDegree_add_le _ _).trans_lt ((max_le_max (natDegree_mul_le_of_le hu hg)
      (natDegree_mul_le_of_le hv hE)).trans_lt hb₃))
    (by simpa using hc)
  simp only [hb, forall_and, h₁, h₂, h₃]

private theorem trial_iff (a : List ℤ) :
    (∃ w : pols × List ℤ, trial (a, w)) ↔
      Certified (tracePolys a).1 (tracePolys a).2 (periodPoly a) := by
  have signs (g : List ℤ) (ln ld rn rd : ℤ) (hl : 0 < ld) (hr : 0 < rd) :
      (-2 * ld < ln ∧ ln * rd < rn * ld ∧ rn < 2 * rd ∧
        (sizedEval g ln ld).1 * (sizedEval g rn rd).1 < 0) ↔
      (-(2 : ℚ) < (ln : ℚ) / ld ∧ (ln : ℚ) / ld < (rn : ℚ) / rd ∧ (rn : ℚ) / rd < 2 ∧
        (P g).eval₂ ZQ ((ln : ℚ) / ld) * (P g).eval₂ ZQ ((rn : ℚ) / rd) < 0) := by
    have hl' : (0 : ℚ) < ld := by exact_mod_cast hl
    have hr' : (0 : ℚ) < rd := by exact_mod_cast hr
    rw [lt_div_iff₀ hl', div_lt_div_iff₀ hl' hr', div_lt_iff₀ hr']
    apply and_congr (by exact_mod_cast Iff.rfl)
    apply and_congr (by exact_mod_cast Iff.rfl)
    apply and_congr (by exact_mod_cast Iff.rfl)
    have hcast : ((sizedEval g ln ld).1 * (sizedEval g rn rd).1 < 0) ↔
        (((sizedEval g ln ld).1 : ℚ) * ((sizedEval g rn rd).1 : ℚ) < 0) := by
      exact_mod_cast Iff.rfl
    rw [hcast, (sizedEval_spec g ln ld hl.ne').1, (sizedEval_spec g rn rd hr.ne').1,
      mul_mul_mul_comm, ← neg_pos, ← mul_neg,
      mul_pos_iff_of_pos_left (mul_pos (pow_pos hl' _) (pow_pos hr' _)), neg_pos]
  constructor
  · rintro ⟨w, h⟩
    let b : Input := (a, w)
    rcases (show trial b from h) with ⟨hd, he, hf, hl, hr, h₁, h₂, h₃, h₄, hid⟩
    obtain ⟨id₁, id₂, id₃⟩ := (identities_iff b).mp hid
    exact ⟨P (gList b), P (qList b), P (rList b), P (uList b), P (vList b),
      val b 0, val b 1, val b 2, (val b 3 : ℚ) / val b 4, (val b 5 : ℚ) / val b 6,
      hd, he, hf, id₁, id₂, id₃,
      (signs _ _ _ _ _ hl hr).mp ⟨h₁, h₂, h₃, h₄⟩⟩
  · rintro ⟨g, q, r, u, v, d, e, f, l, s, hd, he, hf, h₁, h₂, h₃, hs⟩
    obtain ⟨lg, rfl⟩ := repr g
    obtain ⟨lq, rfl⟩ := repr q
    obtain ⟨lr, rfl⟩ := repr r
    obtain ⟨lu, rfl⟩ := repr u
    obtain ⟨lv, rfl⟩ := repr v
    have hld : (0 : ℤ) < l.den := by exact_mod_cast l.den_pos
    have hsd : (0 : ℤ) < s.den := by exact_mod_cast s.den_pos
    obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := (signs lg l.num l.den s.num s.den hld hsd).mpr (by
      simpa only [Int.cast_natCast, Rat.num_div_den] using hs)
    refine ⟨([lg, lq, lr, lu, lv], [d, e, f, l.num, l.den, s.num, s.den]), ?_⟩
    refine ⟨hd, he, hf, hld, hsd, hs₁, hs₂, hs₃, hs₄, ?_⟩
    apply (identities_iff _).mpr
    exact ⟨h₁, h₂, h₃⟩

private theorem trace_cert (a : List ℤ) :
    Certified (tracePolys a).1 (tracePolys a).2 (periodPoly a) ↔ traceRoot a := by
  rw [certified_iff]
  have hc (t : ℝ) : (aeval t (tracePolys a).1, aeval t (tracePolys a).2) =
      remList (Int.castRingHom ℝ) t a := by
    let f : Polynomial ℤ →ₐ[ℤ] ℝ := aeval t
    have hX : f.toRingHom X = t := aeval_X t
    have hC (k : ℤ) : f.toRingHom (C k) = (k : ℝ) := aeval_C t k
    have h := map_remList f.toRingHom C X a
    simp only [Function.comp_def, hC, hX] at h
    exact h
  have hp (t : ℝ) : aeval t (periodPoly a) = periodic t (period a) := by
    let f : Polynomial ℤ →ₐ[ℤ] ℝ := aeval t
    have hX : f.toRingHom X = t := aeval_X t
    have h := map_periodic f.toRingHom X (period a)
    rw [hX] at h
    exact h
  simp only [traceRoot, ← hc, hp, Prod.mk.injEq, and_assoc]

open OMA.R_mo_50022_R1_H2_R1 (primrec_int_add primrec_int_mul)

private theorem zneg : Primrec (fun x : ℤ => -x) :=
  (primrec_int_mul.comp (Primrec.const (-1)) Primrec.id).of_eq fun x => neg_one_mul x

private theorem zsub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp fst (zneg.comp snd)).to₂.of_eq fun _ _ => (sub_eq_add_neg _ _).symm

private theorem zlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  refine (Primrec.eq.comp (nat_mod.comp (Primrec.encode.comp zsub) (Primrec.const 2))
    (Primrec.const 1)).primrecRel.of_eq fun x y => ?_
  change encode (x - y) % 2 = 1 ↔ x < y
  rw [← sub_neg]
  cases x - y with
  | ofNat n =>
    change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0
    omega
  | negSucc n =>
    change (2 * n + 1) % 2 = 1 ↔ Int.negSucc n < 0
    omega

private theorem znat : Primrec (Int.ofNat : ℕ → ℤ) := by
  refine (nat_rec₁ (0 : ℤ)
    (primrec_int_add.comp snd (Primrec.const 1)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + (1 : ℤ)) ih

private theorem pfactorial : Primrec Nat.factorial := by
  refine (nat_rec₁ 1 (nat_mul.comp (Primrec.succ.comp fst) snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [Nat.factorial_succ] using congrArg (fun v => (n + 1) * v) ih

private theorem pperiod : Primrec periodList := by
  have hcoeff := list_getD (0 : ℤ)
  have hp : PrimrecRel (fun (a : List ℤ) (i : ℕ) => a.getD i 0 ≠ 0) :=
    (Primrec.eq.comp hcoeff (Primrec.const 0)).not
  have hd := nat_findGreatest list_length hp
  exact pfactorial.comp (Primrec.succ.comp (nat_mul.comp (Primrec.const 2) hd))

private theorem padvance : Primrec₂ (advance (R := ℤ)) :=
  ((zneg.comp (snd.comp snd)).pair
    (primrec_int_add.comp (fst.comp snd) (primrec_int_mul.comp fst (snd.comp snd)))).to₂

private theorem premList : Primrec₂ (fun (x : ℤ) (a : List ℤ) => remList id x a) := by
  let step (x : ℤ × List ℤ) (k : ℤ × (ℤ × ℤ)) :=
    let v := advance x.1 k.2
    (k.1 + v.1, v.2)
  have h : Primrec (fun x : (ℤ × List ℤ) × (ℤ × (ℤ × ℤ)) =>
      advance x.1.1 x.2.2) := padvance.comp (fst.comp fst) (snd.comp snd)
  have hs : Primrec₂ step :=
    ((primrec_int_add.comp (fst.comp snd) (fst.comp h)).pair (snd.comp h)).to₂
  exact (list_foldr snd (Primrec.const (0, 0)) hs).to₂

private theorem premPow : Primrec₂ (remPow (R := ℤ)) :=
  nat_rec (Primrec.const (1, 0)) (padvance.comp fst (snd.comp snd)).to₂

private theorem pperiodic : Primrec₂ (periodic (R := ℤ)) := by
  have h := premPow
  have h₁ := zsub.comp (fst.comp h) (Primrec.const 1)
  exact (primrec_int_add.comp (primrec_int_mul.comp h₁ h₁)
    (primrec_int_mul.comp (snd.comp h) (snd.comp h))).to₂

private theorem psizedEval : Primrec (fun x : List ℤ × (ℤ × ℤ) => sizedEval x.1 x.2.1 x.2.2) := by
  let step (x : List ℤ × (ℤ × ℤ)) (k : ℤ × (ℤ × ℤ)) :=
    let d := x.2.2 * k.2.2
    (k.1 * d + x.2.1 * k.2.1, d)
  have h : Primrec (fun x : (List ℤ × (ℤ × ℤ)) × (ℤ × (ℤ × ℤ)) =>
      x.1.2.2 * x.2.2.2) :=
    primrec_int_mul.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))
  have hs : Primrec₂ step :=
    ((primrec_int_add.comp (primrec_int_mul.comp (fst.comp snd) h)
      (primrec_int_mul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))).pair h).to₂
  exact list_foldr fst (Primrec.const (0, 1)) hs

private theorem pval (i : ℕ) : Primrec (fun b : Input => val b i) :=
  (list_getD 0).comp (snd.comp snd) (Primrec.const i)

private theorem plist (i : ℕ) : Primrec (fun b : Input => b.2.1.getD i ([] : List ℤ)) :=
  (list_getD []).comp (fst.comp snd) (Primrec.const i)

private theorem pcount : Primrec count := by
  unfold count gList qList rList uList vList
  apply Primrec.succ.comp
  repeat
    first
    | exact pperiod.comp fst
    | exact fst
    | exact plist _
    | exact Primrec.const _
    | apply nat_add.comp
    | apply nat_mul.comp
    | apply list_length.comp

private theorem pidentities : PrimrecRel identities := by
  let b : Input × ℕ → Input := Prod.fst
  have hx : Primrec (fun i : Input × ℕ => (i.2 : ℤ)) := znat.comp snd
  have hv (k : ℕ) : Primrec (fun i => val (b i) k) := (pval k).comp fst
  have heval (k : ℕ) : Primrec (fun i =>
      (sizedEval ((b i).2.1.getD k []) (i.2 : ℤ) 1).1) :=
    fst.comp (psizedEval.comp (((plist k).comp fst).pair (hx.pair (Primrec.const 1))))
  have ha := premList.comp hx (fst.comp (fst : Primrec b))
  have hp := pperiodic.comp hx (pperiod.comp (fst.comp (fst : Primrec b)))
  change PrimrecPred (fun i : Input × ℕ => identities i.1 i.2)
  unfold identities gList qList rList uList vList
  exact (Primrec.eq.comp (primrec_int_mul.comp (hv 0) (fst.comp ha))
      (primrec_int_mul.comp (heval 0) (heval 1))).and
    ((Primrec.eq.comp (primrec_int_mul.comp (hv 1) (snd.comp ha))
      (primrec_int_mul.comp (heval 0) (heval 2))).and
    (Primrec.eq.comp (primrec_int_add.comp (primrec_int_mul.comp (heval 3) (heval 0))
      (primrec_int_mul.comp (heval 4) hp)) (hv 2)))

private theorem pball {α : Type} [Primcodable α] {n : α → ℕ} (hn : Primrec n)
    {p : α → ℕ → Prop} [DecidableRel p] (hp : PrimrecRel p) :
    PrimrecPred (fun a => ∀ i < n a, p a i) := by
  let q (a : α) (i : ℕ) := i ≠ 0 ∧ ¬ p a i.pred
  have hq : PrimrecRel q :=
    (Primrec.eq.comp snd (Primrec.const 0)).not.and (hp.comp fst (Primrec.pred.comp snd)).not
  refine (Primrec.eq.comp (nat_findGreatest hn hq) (Primrec.const 0)).of_eq fun a => ?_
  constructor
  · intro h i hi
    by_contra! he
    have hh : i + 1 ≤ Nat.findGreatest (q a) (n a) :=
      Nat.le_findGreatest (by omega) ⟨by omega, by simpa using he⟩
    omega
  · intro h
    by_contra! he
    obtain ⟨hnz, hh⟩ := Nat.findGreatest_of_ne_zero (P := q a) rfl he
    apply hh
    exact h _ ((Nat.pred_lt he).trans_le (Nat.findGreatest_le (P := q a) (n a)))

private theorem ptrial : PrimrecPred trial := by
  have he (i j : ℕ) : Primrec (fun b : Input => (sizedEval (gList b) (val b i) (val b j)).1) :=
    fst.comp (psizedEval.comp ((plist 0).pair ((pval i).pair (pval j))))
  unfold trial
  repeat
    first
    | exact pval _
    | exact Primrec.const _
    | exact he _ _
    | exact pball pcount pidentities
    | apply PrimrecPred.and
    | apply PrimrecPred.not
    | apply Primrec.eq.comp
    | apply zlt.comp
    | apply primrec_int_mul.comp

private noncomputable instance trialDecidable (b : Input) : Decidable (trial b) := Classical.propDecidable _

private theorem searchTrial : REPred (fun a : List ℤ => ∃ w : pols × List ℤ, trial (a, w)) := by
  let test (a : List ℤ) (w : pols × List ℤ) : Option Unit :=
    if trial (a, w) then some () else none
  have ht : Primrec₂ test := by
    exact (Primrec.ite ptrial (Primrec.const (some ())) (Primrec.const none)).to₂
  let w := Denumerable.ofNat (pols × List ℤ)
  have hw : Computable₂ (fun a i => test a (w i)) :=
    ((ht.comp fst ((Primrec.ofNat _).comp snd)).to₂).to_comp
  have h := Partrec.rfindOpt hw
  refine h.dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i, v, hv⟩
    by_cases hw : trial (a, w i)
    · exact ⟨_, hw⟩
    · simp [test, hw] at hv
  · rintro ⟨v, hv⟩
    refine ⟨encode v, (), ?_⟩
    have he : w (encode v) = v := Denumerable.ofNat_encode v
    simp [he, test, hv]

private theorem rootRE : REPred (fun a : List ℤ =>
    ∃ z : ℂ, ‖z‖ = 1 ∧ (P a).eval₂ (Int.castRingHom ℂ) z = 0 ∧
      z ^ (2 * (P a).natDegree + 1).factorial ≠ 1) :=
  searchTrial.of_eq fun a => (trial_iff a).trans ((trace_cert a).trans (trace_iff a))

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.rootRE
