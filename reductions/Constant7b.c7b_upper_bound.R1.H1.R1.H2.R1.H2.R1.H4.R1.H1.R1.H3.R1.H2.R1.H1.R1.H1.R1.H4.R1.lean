import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Filter
open scoped Topology

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

private noncomputable def halfPeriod : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

private def exponent : ℝ := 8 * (10 : ℝ) ^ 9

private def atanTerm (x : ℚ) (n : ℕ) : ℚ :=
  (-1) ^ n * x ^ (2 * n + 1) / (↑(2 * n + 1) : ℚ)

private def piApprox (N : ℕ) : ℚ :=
  16 * (∑ n ∈ Finset.range N, atanTerm 5⁻¹ n) -
    4 * (∑ n ∈ Finset.range N, atanTerm 239⁻¹ n)

private def periodCoeff (n : ℕ) : ℚ :=
  (∏ j ∈ Finset.range n, ((1 / 2 : ℚ) + (j : ℚ))) / (n.factorial : ℚ)

private def periodApprox (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, periodCoeff n / (↑(4 * n + 1) : ℚ)

private def dot (a b c q p r : ℤ) : ℤ := a * p + b * r - c * q

private theorem detects (a b c q₁ p₁ r₁ q₂ p₂ r₂ q₃ p₃ r₃ : ℤ)
    (hg : Int.gcd a (Int.gcd b c) = 1)
    (hq₁ : q₁ % 2 = 1) (hp₁ : p₁ % 2 = 1) (hr₁ : r₁ % 2 = 0)
    (hq₂ : q₂ % 2 = 1) (hp₂ : p₂ % 2 = 0) (hr₂ : r₂ % 2 = 1)
    (hq₃ : q₃ % 2 = 1) (hp₃ : p₃ % 2 = 1) (hr₃ : r₃ % 2 = 1) :
    dot a b c q₁ p₁ r₁ ≠ 0 ∨ dot a b c q₂ p₂ r₂ ≠ 0 ∨ dot a b c q₃ p₃ r₃ ≠ 0 := by
  by_contra! h
  have mod_dot (q p r : ℤ) (hzero : dot a b c q p r = 0) :
      (a % 2 * (p % 2) + b % 2 * (r % 2) - c % 2 * (q % 2)) % 2 = 0 := by
    have hm := congrArg (fun n : ℤ => n % 2) hzero
    simpa only [dot, Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod,
      Int.zero_emod] using hm
  have h₁ := mod_dot q₁ p₁ r₁ h.1
  have h₂ := mod_dot q₂ p₂ r₂ h.2.1
  have h₃ := mod_dot q₃ p₃ r₃ h.2.2
  simp only [hq₁, hp₁, hr₁, hq₂, hp₂, hr₂, hq₃, hp₃, hr₃, mul_one, mul_zero,
    add_zero, zero_add] at h₁ h₂ h₃
  have ha : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
  have hb : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero (by omega)
  have hc : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero (by omega)
  have hd := Int.dvd_coe_gcd ha (Int.dvd_coe_gcd hb hc)
  rw [hg] at hd
  norm_num at hd

private theorem bound_of_hit {B : ℕ} (hB : 0 < B) (a b c q p r : ℤ)
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (hq : 0 < q) (hqmax : (q : ℝ) ≤ Real.exp (exponent * Real.log (2 * (B : ℝ))))
    (hp : |(q : ℝ) * Real.pi - (p : ℝ)| ≤ 1 / (4 * (B : ℝ)))
    (hr : |(q : ℝ) * halfPeriod - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)))
    (hd : dot a b c q p r ≠ 0) :
    Real.exp (-(exponent * Real.log (2 : ℝ))) / 2 *
      Real.exp (-(exponent * Real.log (B : ℝ))) ≤
      |(a : ℝ) * Real.pi + (b : ℝ) * halfPeriod - (c : ℝ)| := by
  let L := (a : ℝ) * Real.pi + (b : ℝ) * halfPeriod - (c : ℝ)
  let e := (a : ℝ) * ((q : ℝ) * Real.pi - (p : ℝ)) +
    (b : ℝ) * ((q : ℝ) * halfPeriod - (r : ℝ))
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hAbs (x : ℤ) (hx : x.natAbs ≤ B) : |(x : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hx
  have hquarter : (B : ℝ) * (1 / (4 * (B : ℝ))) = 1 / 4 := by
    field_simp
  have hterm (x : ℤ) (hx : x.natAbs ≤ B) (v : ℝ)
      (hv : |v| ≤ 1 / (4 * (B : ℝ))) : |(x : ℝ) * v| ≤ 1 / 4 := by
    rw [abs_mul, ← hquarter]
    exact mul_le_mul (hAbs x hx) hv (abs_nonneg _) hBR.le
  have he : |e| ≤ 1 / 2 := by
    dsimp [e]
    linarith [abs_add_le ((a : ℝ) * ((q : ℝ) * Real.pi - (p : ℝ)))
      ((b : ℝ) * ((q : ℝ) * halfPeriod - (r : ℝ))),
      hterm a ha _ hp, hterm b hb _ hr]
  have hidentity : ((dot a b c q p r : ℤ) : ℝ) = (q : ℝ) * L - e := by
    dsimp [dot, L, e]
    push_cast
    ring
  have hInt : (1 : ℝ) ≤ |((dot a b c q p r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hd
  have hprod : (1 / 2 : ℝ) ≤ (q : ℝ) * |L| := by
    rw [hidentity] at hInt
    have htri := abs_sub ((q : ℝ) * L) e
    rw [abs_mul, abs_of_pos hqR] at htri
    linarith
  have hscale := hprod.trans (mul_le_mul_of_nonneg_right hqmax (abs_nonneg L))
  have hdiv : (1 / 2 : ℝ) / Real.exp (exponent * Real.log (2 * (B : ℝ))) ≤ |L| := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [mul_comm] using hscale
  have hsplit :
      -(exponent * Real.log (2 : ℝ)) + -(exponent * Real.log (B : ℝ)) =
        -(exponent * Real.log (2 * (B : ℝ))) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hBR.ne']
    ring
  calc
    _ = Real.exp (-(exponent * Real.log (2 * (B : ℝ)))) / 2 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, hsplit]
    _ = (1 / 2 : ℝ) / Real.exp (exponent * Real.log (2 * (B : ℝ))) := by
      rw [Real.exp_neg]
      ring
    _ ≤ |L| := hdiv

private def rationalHit (B : ℕ) (pParity rParity : ℤ) : Prop :=
  ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = pParity ∧ r % 2 = rParity ∧
    ∀ᶠ n : ℕ in atTop,
      |(q : ℚ) * piApprox n - (p : ℚ)| ≤ 1 / (4 * (B : ℚ)) ∧
      |(q : ℚ) * periodApprox n - (r : ℚ)| ≤ 1 / (4 * (B : ℚ))

private theorem realHit
    (hpi : Tendsto (fun N => (piApprox N : ℝ)) atTop (𝓝 Real.pi))
    (hperiod : Tendsto (fun N => (periodApprox N : ℝ)) atTop (𝓝 halfPeriod))
    (B : ℕ) (hB : 0 < B) (u v : ℤ) (h : rationalHit B u v) :
    ∃ q p r : ℤ, 0 < q ∧
      (q : ℝ) ≤ Real.exp (exponent * Real.log (2 * (B : ℝ))) ∧
      q % 2 = 1 ∧ p % 2 = u ∧ r % 2 = v ∧
      |(q : ℝ) * Real.pi - (p : ℝ)| ≤ 1 / (4 * (B : ℝ)) ∧
      |(q : ℝ) * halfPeriod - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)) := by
  obtain ⟨q,p,r,hq,hQ,hqm,hpm,hrm,he⟩ := h
  refine ⟨q,p,r,hq,?_,hqm,hpm,hrm,?_,?_⟩
  · have hpos : 0 < (2 : ℝ) * (B : ℝ) := by positivity
    rw [show exponent = ((8 * 10 ^ 9 : ℕ) : ℝ) by norm_num [exponent],
      Real.exp_nat_mul, Real.exp_log hpos]
    exact_mod_cast hQ
  · refine le_of_tendsto ((tendsto_const_nhds.mul hpi).sub tendsto_const_nhds).abs ?_
    filter_upwards [he] with n hn
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 hn.1
  · refine le_of_tendsto ((tendsto_const_nhds.mul hperiod).sub tendsto_const_nhds).abs ?_
    filter_upwards [he] with n hn
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 hn.2

def H1 : Prop := Tendsto (fun N => (piApprox N : ℝ)) atTop (𝓝 Real.pi)

def H2 : Prop := Tendsto (fun N => (periodApprox N : ℝ)) atTop (𝓝 halfPeriod)

-- At each height three rational approximation vectors span modulo two.
def H3 : Prop :=
  ∀ B : ℕ, 0 < B → rationalHit B 1 0 ∧ rationalHit B 0 1 ∧ rationalHit B 1 1

theorem main : H1 → H2 → H3 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro hpi hperiod h₃
  refine ⟨exponent, by norm_num [exponent], by norm_num [exponent],
    Real.exp (-(exponent * Real.log (2 : ℝ))) / 2, by positivity, ?_⟩
  intro a b c ha _ _ hg _ _
  let B := max a.natAbs b.natAbs
  have hB : 0 < B := (Int.natAbs_pos.mpr (ne_of_gt ha)).trans_le (le_max_left _ _)
  obtain ⟨h₁, h₂, h₃⟩ := h₃ B hB
  obtain ⟨q₁,p₁,r₁,hq₁,hQ₁,hqm₁,hpm₁,hrm₁,hp₁,hr₁⟩ := realHit hpi hperiod B hB 1 0 h₁
  obtain ⟨q₂,p₂,r₂,hq₂,hQ₂,hqm₂,hpm₂,hrm₂,hp₂,hr₂⟩ := realHit hpi hperiod B hB 0 1 h₂
  obtain ⟨q₃,p₃,r₃,hq₃,hQ₃,hqm₃,hpm₃,hrm₃,hp₃,hr₃⟩ := realHit hpi hperiod B hB 1 1 h₃
  have step (q p r : ℤ) (hq : 0 < q)
      (hQ : (q : ℝ) ≤ Real.exp (exponent * Real.log (2 * (B : ℝ))))
      (hp : |(q : ℝ) * Real.pi - (p : ℝ)| ≤ 1 / (4 * (B : ℝ)))
      (hr : |(q : ℝ) * halfPeriod - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)))
      (hd : dot a b c q p r ≠ 0) :
      Real.exp (-(exponent * Real.log (2 : ℝ))) / 2 *
        Real.exp (-(exponent * Real.log (max (a.natAbs : ℝ) (b.natAbs : ℝ)))) ≤
        |(a : ℝ) * Real.pi + (b : ℝ) * halfPeriod - (c : ℝ)| := by
    simpa only [B, Nat.cast_max] using
      bound_of_hit hB a b c q p r (le_max_left _ _) (le_max_right _ _) hq hQ hp hr hd
  rcases detects a b c q₁ p₁ r₁ q₂ p₂ r₂ q₃ p₃ r₃ hg
      hqm₁ hpm₁ hrm₁ hqm₂ hpm₂ hrm₂ hqm₃ hpm₃ hrm₃ with hd | hd | hd
  · exact step q₁ p₁ r₁ hq₁ hQ₁ hp₁ hr₁ hd
  · exact step q₂ p₂ r₂ hq₂ hQ₂ hp₂ hr₂ hd
  · exact step q₃ p₃ r₃ hq₃ hQ₃ hp₃ hr₃ hd

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
