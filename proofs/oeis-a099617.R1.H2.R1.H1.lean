import OMAReductions.R_oeis_a099617_R1_H2_R1
import Mathlib

/-!
# The prime-index zigzag number is a unit modulo its index

Work in characteristic `p`. Put `a n = E n / n!` for `n < p` and let `g` be the truncated
series `∑_{n<p} a n X^n`. The recurrence says `2 g' = 1 + g^2` holds coefficientwise in all
degrees `< p - 1`; in degree `p - 1` the defect is `2 E p / (p-1)!`. If `p ∣ E p`, then the
Riccati equation holds through degree `p - 1`. Over `R = (ZMod p)[ι]` with `ι^2 = -1` the
Moebius change `h = (g - ι)/(g + ι)` linearises it to `h' = ι h` through degree `p - 1`.
Comparing coefficients downwards from degree `p - 1` (where `p = 0` kills the left side)
forces `h(0) = 0`, i.e. `ι = 1`, so `2 = 0`, which is impossible for odd `p`.
-/

namespace ZigzagPrimeAux

open PowerSeries

/-- The Riccati obstruction in characteristic `p`. -/
theorem riccati_obstruction {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) (hp : 1 ≤ p)
    (hpR : (p : R) = 0) (ι : R) (hι : ι * ι = -1) (h2 : IsUnit (2 : R))
    (g : R⟦X⟧) (hg0 : constantCoeff g = 1)
    (hQ : ∀ n < p, coeff n (1 + g ^ 2 - (d⁄dX R g + d⁄dX R g)) = 0) : False := by
  have hcc : (C ι : R⟦X⟧) * C ι = -1 := by
    rw [← map_mul, hι, map_neg, map_one]
  have hunit0 : IsUnit (1 + ι) := by
    refine IsUnit.of_mul_eq_one ((1 - ι) * ↑h2.unit⁻¹) ?_
    have e : (1 + ι) * (1 - ι) = 2 := by linear_combination (-1 : R) * hι
    rw [← mul_assoc, e]
    exact h2.mul_val_inv
  have hu : IsUnit (g + C ι) := by
    rw [isUnit_iff_constantCoeff, map_add, hg0, constantCoeff_C]
    exact hunit0
  obtain ⟨U, hU⟩ := hu
  have hdu : d⁄dX R (g + C ι) = d⁄dX R g := by
    rw [map_add, derivative_C, add_zero]
  have hdw0 : d⁄dX R (↑U⁻¹ : R⟦X⟧) = -(↑U⁻¹ : R⟦X⟧) ^ 2 * d⁄dX R g := by
    rw [derivative_inv, hU, hdu]
  have hwu0 : (↑U⁻¹ : R⟦X⟧) * (g + C ι) = 1 := by
    rw [← hU]
    exact U.inv_mul
  generalize (↑U⁻¹ : R⟦X⟧) = w at hdw0 hwu0
  have hdh : d⁄dX R ((g - C ι) * w) =
      d⁄dX R g * w + (g - C ι) * (-w ^ 2 * d⁄dX R g) := by
    rw [Derivation.leibniz, hdw0, map_sub, derivative_C, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  have key : d⁄dX R ((g - C ι) * w) - C ι * ((g - C ι) * w) =
      -(C ι * w ^ 2) * (1 + g ^ 2 - (d⁄dX R g + d⁄dX R g)) := by
    rw [hdh]
    linear_combination (-(d⁄dX R g * w - C ι * w * (g - C ι))) * hwu0 + (C ι * w ^ 2) * hcc
  have hcoef : ∀ n < p, coeff (n + 1) ((g - C ι) * w) * ((n : R) + 1) =
      ι * coeff n ((g - C ι) * w) := by
    intro n hn
    have h1 := congrArg (coeff n) key
    have h2' : coeff n (-(C ι * w ^ 2) * (1 + g ^ 2 - (d⁄dX R g + d⁄dX R g))) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [hQ x.2 (by omega), mul_zero]
    rw [h2', map_sub, coeff_derivative, coeff_C_mul] at h1
    exact sub_eq_zero.mp h1
  have hι0 : ∀ x : R, ι * x = 0 → x = 0 := by
    intro x hx
    have e : x = -(ι * (ι * x)) := by linear_combination x * hι
    rw [e, hx, mul_zero, neg_zero]
  have htop : coeff (p - 1) ((g - C ι) * w) = 0 := by
    have e := hcoef (p - 1) (by omega)
    have hc : ((p - 1 : ℕ) : R) + 1 = 0 := by
      rw [Nat.cast_sub hp, Nat.cast_one, hpR]
      ring
    rw [hc, mul_zero] at e
    exact hι0 _ e.symm
  have hback : ∀ k, k ≤ p - 1 → coeff (p - 1 - k) ((g - C ι) * w) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact htop
    | succ k ih =>
      intro hk
      have e := hcoef (p - 1 - (k + 1)) (by omega)
      have hidx : p - 1 - (k + 1) + 1 = p - 1 - k := by omega
      rw [hidx, ih (by omega), zero_mul] at e
      exact hι0 _ e.symm
  have h0 : coeff 0 ((g - C ι) * w) = 0 := by
    have e := hback (p - 1) le_rfl
    rwa [Nat.sub_self] at e
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, hg0, constantCoeff_C] at h0
  have hw1 := congrArg constantCoeff hwu0
  rw [map_mul, map_one, map_add, hg0, constantCoeff_C] at hw1
  have h1ι : (1 : R) - ι = 0 := by
    calc (1 : R) - ι = (1 - ι) * (constantCoeff w * (1 + ι)) := by rw [hw1, mul_one]
      _ = ((1 - ι) * constantCoeff w) * (1 + ι) := by ring
      _ = 0 := by rw [h0, zero_mul]
  have htwo : (2 : R) = 0 := by linear_combination (1 + ι) * h1ι + hι
  exact h2.ne_zero htwo

/-- `E k / k!` in `ZMod p`. -/
noncomputable def zz (E : ℕ → ℕ) (p k : ℕ) : ZMod p :=
  (E k : ZMod p) * ((Nat.factorial k : ℕ) : ZMod p)⁻¹

theorem zz_zero (E : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (h0 : E 0 = 1) : zz E p 0 = 1 := by
  simp [zz, h0]

theorem zz_one (E : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (h1 : E 1 = 1) : zz E p 1 = 1 := by
  simp [zz, h1]

/-- The truncated series of `E n / n!` satisfies the Riccati equation through degree `p - 1`
when `p ∣ E p`. -/
theorem truncated_riccati (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j))
    (p : ℕ) [hpf : Fact p.Prime] (hp5 : 5 ≤ p) (hdvd : p ∣ E p)
    (gK : (ZMod p)⟦X⟧) (hgK : ∀ k, coeff k gK = if k < p then zz E p k else 0) :
    ∀ n < p, coeff n (1 + gK ^ 2 - (d⁄dX (ZMod p) gK + d⁄dX (ZMod p) gK)) = 0 := by
  have hpp : p.Prime := hpf.out
  have hfact : ∀ m < p, ((Nat.factorial m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := (Nat.Prime.dvd_factorial hpp).mp h
    omega
  have hcoefK : ∀ k < p, coeff k gK = zz E p k := by
    intro k hk
    rw [hgK k, if_pos hk]
  have hEp : (E p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hsum : ∀ n < p, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 gK * coeff x.2 gK =
      ∑ k ∈ Finset.range (n + 1), zz E p k * zz E p (n - k) := by
    intro n hn
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    rw [hcoefK k (by omega), hcoefK (n - k) (by omega)]
  -- the binomial identity in `ZMod p`
  have hS : ∀ n, 1 ≤ n → n < p →
      ((Nat.factorial n : ℕ) : ZMod p) * (∑ k ∈ Finset.range (n + 1), zz E p k * zz E p (n - k)) =
        2 * (E (n + 1) : ZMod p) := by
    intro n hn1 hnp
    have hr := hrec n hn1
    have hr' : ((2 * E (n + 1) : ℕ) : ZMod p) =
        ((∑ j ∈ Finset.range (n + 1), n.choose j * E j * E (n - j) : ℕ) : ZMod p) := by
      rw [hr]
    push_cast at hr'
    rw [hr', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfk := hfact k (by omega)
    have hfnk := hfact (n - k) (by omega)
    have hc : ((n.choose k : ℕ) : ZMod p) * ((Nat.factorial k : ℕ) : ZMod p) *
        ((Nat.factorial (n - k) : ℕ) : ZMod p) = ((Nat.factorial n : ℕ) : ZMod p) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hk', Nat.cast_mul, Nat.cast_mul]
    rw [← hc]
    simp only [zz]
    have eA := mul_inv_cancel₀ hfk
    have eB := mul_inv_cancel₀ hfnk
    linear_combination
      ((n.choose k : ℕ) * (E k : ZMod p) * (E (n - k) : ZMod p) *
        ((Nat.factorial (n - k) : ℕ) : ZMod p) * (((Nat.factorial (n - k) : ℕ) : ZMod p))⁻¹) * eA +
      ((n.choose k : ℕ) * (E k : ZMod p) * (E (n - k) : ZMod p)) * eB
  intro n hn
  rw [map_sub, map_add, map_add, coeff_one, pow_two, coeff_mul, hsum n hn, coeff_derivative]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [if_pos rfl, hgK (0 + 1), if_pos (by omega)]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self,
      Nat.cast_zero, mul_one]
    rw [zz_zero E p h0, zz_one E p h1]
    ring
  · rw [if_neg (by omega)]
    have hfn := hfact n hn
    by_cases hlt : n + 1 < p
    · have hsumv : ∑ k ∈ Finset.range (n + 1), zz E p k * zz E p (n - k) =
          2 * (E (n + 1) : ZMod p) * (((Nat.factorial n : ℕ) : ZMod p))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hfn, ← hS n hn0 hn]
        exact mul_comm _ _
      have hfn1 : ((Nat.factorial (n + 1) : ℕ) : ZMod p) =
          ((n : ZMod p) + 1) * ((Nat.factorial n : ℕ) : ZMod p) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hn1 : (n : ZMod p) + 1 ≠ 0 := by
        intro h
        apply hfact (n + 1) hlt
        rw [hfn1, h, zero_mul]
      rw [hgK (n + 1), if_pos hlt, hsumv]
      simp only [zz]
      rw [hfn1, mul_inv]
      linear_combination (-2 * (E (n + 1) : ZMod p) * (((Nat.factorial n : ℕ) : ZMod p))⁻¹) *
        (inv_mul_cancel₀ hn1)
    · have hnp : n + 1 = p := by omega
      have hE0 : (E (n + 1) : ZMod p) = 0 := by rw [hnp]; exact hEp
      have hsum0 : ∑ k ∈ Finset.range (n + 1), zz E p k * zz E p (n - k) = 0 := by
        have e := hS n hn0 hn
        rw [hE0, mul_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact absurd h hfn
        · exact h
      rw [hgK (n + 1), if_neg hlt, hsum0]
      ring

end ZigzagPrimeAux

theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R1.H1 := by
  intro E h0 h1 hrec p hpp hp5 hdvd
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨gK, hgK⟩ : ∃ gK : PowerSeries (ZMod p), ∀ k, PowerSeries.coeff k gK =
      if k < p then ZigzagPrimeAux.zz E p k else 0 :=
    ⟨PowerSeries.mk fun k => if k < p then ZigzagPrimeAux.zz E p k else 0,
      fun k => PowerSeries.coeff_mk _ _⟩
  have hQK := ZigzagPrimeAux.truncated_riccati E h0 h1 hrec p hp5 hdvd gK hgK
  obtain ⟨f, hf⟩ : ∃ f : Polynomial (ZMod p), f = Polynomial.X ^ 2 + Polynomial.C 1 :=
    ⟨_, rfl⟩
  have hdeg : f.degree ≠ 0 := by
    rw [hf]
    exact Polynomial.degree_ne_of_natDegree_ne (n := 0)
      (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)
  haveI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdeg
  have hι : AdjoinRoot.root f * AdjoinRoot.root f = -1 := by
    have e : (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial (ZMod p)).eval₂ (AdjoinRoot.of f)
        (AdjoinRoot.root f) = 0 := by
      rw [← hf]
      exact AdjoinRoot.eval₂_root f
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_one, map_one] at e
    linear_combination e
  have hpR : ((p : ℕ) : AdjoinRoot f) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AdjoinRoot f)) p, ZMod.natCast_self, map_zero]
  have h2K : IsUnit (2 : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h2R : IsUnit (2 : AdjoinRoot f) := by
    have := h2K.map (algebraMap (ZMod p) (AdjoinRoot f))
    rwa [map_ofNat] at this
  have hg0 : PowerSeries.constantCoeff
      (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hgK 0,
      if_pos (by omega), ZigzagPrimeAux.zz_zero E p h0, map_one]
  have hd : PowerSeries.derivative (AdjoinRoot f)
      (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) =
      PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) (PowerSeries.derivative (ZMod p) gK) := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]
  have hQ : ∀ n < p, PowerSeries.coeff n
      (1 + (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) ^ 2 -
        (PowerSeries.derivative (AdjoinRoot f)
            (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) +
          PowerSeries.derivative (AdjoinRoot f)
            (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK))) = 0 := by
    intro n hn
    have e : PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) (1 + gK ^ 2 -
        (PowerSeries.derivative (ZMod p) gK + PowerSeries.derivative (ZMod p) gK)) =
        1 + (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) ^ 2 -
          (PowerSeries.derivative (AdjoinRoot f)
              (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) +
            PowerSeries.derivative (AdjoinRoot f)
              (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK)) := by
      rw [hd, map_sub, map_add, map_add, map_pow, map_one]
    rw [← e, PowerSeries.coeff_map, hQK n hn, map_zero]
  exact ZigzagPrimeAux.riccati_obstruction p (by omega) hpR (AdjoinRoot.root f) hι h2R
    (PowerSeries.map (algebraMap (ZMod p) (AdjoinRoot f)) gK) hg0 hQ
