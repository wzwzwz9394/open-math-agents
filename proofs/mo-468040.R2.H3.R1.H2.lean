import OMAReductions.R_mo_468040_R2_H3_R1

-- Credit: @thesky1231, with OpenAI Codex (GPT-6) assistance.
-- SPDX-License-Identifier: Apache-2.0

/-!
# A lower bound for the absolute mass on the Fourier grid

Source: https://mathoverflow.net/questions/468040 (vidyarthi)
Target: mo-468040.R2.H3.R1.H2, introduced by @snowmanonice in PR #372950.

For each order of the parts, use disjoint intervals about the vertices of
a regular polygon. Flip the signs of the offsets independently. The four
choices at the ends of an edge give an exact product of two differences
of squared chord lengths. The resulting logarithmic estimate has the
correct quadratic term by finite Parseval. A separable quartic error is
absorbed in a one-dimensional Gaussian sum, compared with its integral.

The argument proves this lower bound for all k ≥ 4 and even n ≥ 200000.
It does not address the negative mass or the other hypotheses of the
parent reduction. The identity for the square of a unit chord is adapted
from @damred's reduction mo-468040.R3 (Apache-2.0).
-/

noncomputable section
namespace ATEnergy

open Real MeasureTheory Finset
open scoped BigOperators Classical

/-- The one-dimensional weight, with its quartic correction. -/
def weight (a n t : ℝ) : ℝ := Real.exp (-(a*t^2) - 16*(a*t^2)^2/n)

lemma minorant {u n : ℝ} (hu : 0 ≤ u) (hn : 0 < n) :
    Real.exp (-u) - 2000/n * Real.exp (-(u/2)) ≤
    Real.exp (-u - 16*u^2/n) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u/2 by positivity) 3
  norm_num [sum_range_succ, Nat.factorial] at h
  have h' : 16*u^2 ≤ 2000*Real.exp (u/2) := by linarith only [h, hu, sq_nonneg u]
  have hr := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h' hn.le) (Real.exp_pos (-u)).le
  rw [show Real.exp (-u) * (2000*Real.exp (u/2)/n) =
        2000/n * Real.exp (-(u/2)) by
      rw [show -(u/2) = -u + u/2 by ring, Real.exp_add]
      ring] at hr
  rw [sub_eq_add_neg (-u), Real.exp_add]
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(16*u^2/n)))
    (Real.exp_pos (-u)).le
  linarith only [hr, hl]

lemma outside {u n : ℝ} (hu : n ≤ 1000*u) (hn : 0 < n) :
    Real.exp (-u) - 2000/n * Real.exp (-(u/2)) ≤ 0 := by
  have h : n ≤ 2000*Real.exp (u/2) := by
    linarith only [hu, Real.add_one_le_exp (u/2)]
  have h' : Real.exp (-u) * n ≤ Real.exp (-u) * (2000*Real.exp (u/2)) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  apply sub_nonpos.mpr
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, show -(u/2) = -u + u/2 by ring, Real.exp_add]
  linarith only [h']

lemma weight_anti {a n K : ℝ} (ha : 0 < a) (hn : 0 < n) :
    AntitoneOn (weight a n) (Set.Icc 0 K) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hu : a*x^2 ≤ a*y^2 := by gcongr
  unfold weight
  apply Real.exp_le_exp.mpr
  exact sub_le_sub (neg_le_neg hu) (by gcongr)

lemma half_mass {a n : ℝ} {L : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hcut : n ≤ 1000 * (a * ((L:ℝ)+1)^2)) :
    Real.sqrt (Real.pi/a)/2 - 2000/n * (Real.sqrt (Real.pi/(a/2))/2) ≤
    ∑ j ∈ range (L+1), weight a n j := by
  let K : ℝ := L+1
  let g := weight a n
  let f : ℝ → ℝ := fun t => Real.exp (-a*t^2) - 2000/n * Real.exp (-(a/2)*t^2)
  have ha' : 0 < a/2 := by positivity
  have h1 := integrable_exp_neg_mul_sq ha
  have h2 := (integrable_exp_neg_mul_sq ha').const_mul (2000/n)
  have hf : Integrable f volume := h1.sub h2
  have hc : Continuous g := by unfold g weight; fun_prop
  have hg : IntegrableOn g (Set.Ioc 0 K) volume :=
    hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi : Integrable ((Set.Ioc 0 K).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hg
  have cmp : ∀ x ∈ Set.Ioi (0:ℝ), f x ≤ (Set.Ioc 0 K).indicator g x := by
    intro x hx
    unfold f
    rw [neg_mul, show -(a/2)*x^2 = -(a*x^2/2) by ring]
    by_cases h : x ≤ K
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 K from ⟨hx,h⟩)]
      exact minorant (by positivity) hn
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 K from fun hh => h hh.2)]
      have hle : K ≤ x := (lt_of_not_ge h).le
      have hK : 0 ≤ K := by unfold K; positivity
      exact outside (hcut.trans (show 1000*(a*K^2) ≤ 1000*(a*x^2) by gcongr)) hn
  have hi' := setIntegral_mono_on hf.integrableOn hi.integrableOn measurableSet_Ioi cmp
  have hs : Set.Ioc (0:ℝ) K ⊆ Set.Ioi 0 := fun _ hm => hm.1
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hs] at hi'
  unfold f at hi'
  rw [integral_sub h1.integrableOn h2.integrableOn, integral_const_mul,
    integral_gaussian_Ioi, integral_gaussian_Ioi] at hi'
  refine hi'.trans ?_
  have hsum := AntitoneOn.integral_le_sum (a:=L+1) (x₀:=0) (weight_anti ha hn)
  rw [intervalIntegral.integral_of_le (by positivity)] at hsum
  simpa only [zero_add, Nat.cast_add, Nat.cast_one] using hsum

lemma gaussian_mass {a n : ℝ} {L : ℕ} (ha : 0 < a) (hn : 200000 ≤ n)
    (hcut : n ≤ 1000 * (a * ((L:ℝ)+1)^2))
    (hZ : n ≤ Real.sqrt (Real.pi/a)) :
    Real.exp (-200000/n) * Real.sqrt (Real.pi/a) ≤
      ∑ j : Bool × Fin L, weight a n ((j.2.val:ℝ)+1) := by
  have hn' : 0 < n := by linarith
  have h := half_mass ha hn' hcut
  rw [sum_range_succ'] at h
  have z : weight a n (0:ℝ) = 1 := by simp [weight]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, z] at h
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Fin.sum_univ_eq_sum_range (fun j => weight a n ((j:ℝ)+1)) L] at h
  have hs : Real.sqrt (Real.pi/(a/2)) ≤ 2*Real.sqrt (Real.pi/a) := by
    rw [show Real.pi/(a/2) = 2*(Real.pi/a) by ring, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg _)
  have hs' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
    (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ 2000/n by positivity)
  have hsc : Real.exp (-200000/n) ≤ 1 - 100000/n := by
    rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ht : 0 ≤ 1 - 100000/n := sub_nonneg.mpr ((div_le_iff₀ hn').mpr (by linarith))
    have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (200000/n)) ht
    refine le_trans ?_ hp
    field_simp
    nlinarith
  have hsc' := mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg (Real.pi/a))
  have hg : 1 ≤ Real.sqrt (Real.pi/a)/n := (le_div_iff₀ hn').2 (by simpa using hZ)
  simp only [div_eq_mul_inv] at h hs' hsc' hg ⊢
  linarith only [h, hs', hsc', hg]

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Real Finset
open scoped Classical

def rot (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))

lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma rot_neg (t : ℝ) : rot (-t) = (rot t)⁻¹ := by
  simp [rot, Complex.exp_neg]
lemma rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  simp [rot, mul_add, Complex.exp_add]
lemma rot_sub (s t : ℝ) : rot (s-t) = rot s * (rot t)⁻¹ := by
  rw [sub_eq_add_neg, rot_add, rot_neg]
lemma rot_ne (t : ℝ) : rot t ≠ 0 := Complex.exp_ne_zero _

-- Adapted from @damred, reductions/mo-468040.R3.lean, Apache-2.0.
lemma circle_conj_self (x : ℂ) (hx : ‖x‖ = 1) : star x*x=1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hx]
  norm_num

lemma chord_sq (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (x-y)^2 = (-((‖x-y‖ : ℝ):ℂ)^2)*(x*y) := by
  have hu : star (x-y)*(x*y) = -(x-y) := by
    rw [star_sub]
    calc
      _ = (star x*x)*y - (star y*y)*x := by ring
      _ = _ := by rw [circle_conj_self _ hx,circle_conj_self _ hy];ring
  have h : ((‖x-y‖:ℝ):ℂ)^2 = star (x-y)*(x-y) := by
    rw [←Complex.ofReal_pow,Complex.sq_norm, Complex.star_def,Complex.normSq_eq_conj_mul_self]
  rw [h]
  symm
  calc
    _ = (-(star (x-y)*(x*y)))*(x-y) := by ring
    _ = _ := by rw [hu]; ring

/-- Opposite perturbations of a chord combine exactly. -/
lemma paired_chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    ‖x * rot t - y‖ * ‖x * rot (-t) - y‖ =
      |‖x-y‖^2 - ‖rot t - 1‖^2| := by
  have h0 := rot_ne t
  have h : (x * rot t - y)*(x * (rot t)⁻¹ - y) =
      (x-y)^2 - (x*y)*(rot t - 1)^2*(rot t)⁻¹ := by
    field_simp
    ring
  rw [rot_neg, ← norm_mul, h, chord_sq x y hx hy,
    chord_sq (rot t) 1 (rot_norm t) (norm_one (α:=ℂ))]
  have hp : -((‖x-y‖:ℝ):ℂ)^2*(x*y) -
      x*y*(-((‖rot t-1‖:ℝ):ℂ)^2*(rot t*1))*(rot t)⁻¹ =
        -(↑(‖x-y‖^2-‖rot t-1‖^2 : ℝ) : ℂ)*(x*y) := by
    push_cast
    field_simp
    ring
  rw [hp, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, hx, hy, one_mul, mul_one]

lemma log_one_minus {u : ℝ} (_hu : 0 ≤ u) (hb : u ≤ 1/2) :
    -(u+2*u^2) ≤ Real.log (1-u) := by
  have hp : 0 < 1-u := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have h : (1-u)⁻¹ ≤ u+2*u^2+1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
  linarith

lemma paired_lower {x y : ℂ} {t p : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < ‖x-y‖) (hp : 0 ≤ p) (he : p * ‖x-y‖^2 = 1)
    (hb : p*t^2 ≤ 1/2) :
    0 < ‖x*rot t-y‖ ∧
    2 * Real.log ‖x-y‖ - p*t^2 - 2*(p*t^2)^2 ≤
      Real.log ‖x*rot t-y‖ + Real.log ‖x*rot (-t)-y‖ := by
  have hu : ‖rot t-1‖^2 ≤ t^2 := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t)
    rw [Real.norm_eq_abs] at h
    exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).2 h |>.trans_eq (sq_abs t)
  have hmul : ‖x-y‖^2*(1-p*t^2) ≤ ‖x*rot t-y‖*‖x*rot (-t)-y‖ := by
    rw [paired_chord hx hy, show ‖x-y‖^2*(1-p*t^2) = ‖x-y‖^2-t^2 by
      calc
        _ = ‖x-y‖^2 - p*‖x-y‖^2*t^2 := by ring
        _ = _ := by rw [he, one_mul]]
    exact le_trans (sub_le_sub_left hu _) (le_abs_self _)
  have hl : 0 < 1-p*t^2 := by linarith
  have hp' : 0 < ‖x-y‖^2*(1-p*t^2) := by positivity
  have hd' := hp'.trans_le hmul
  have hz : 0 < ‖x*rot t-y‖ := (pos_of_mul_pos_left hd' (norm_nonneg _))
  have hz' : 0 < ‖x*rot (-t)-y‖ := (pos_of_mul_pos_right hd' (norm_nonneg _))
  have hlog := Real.log_le_log hp' hmul
  rw [Real.log_mul (by positivity) hl.ne', Real.log_pow,
    Real.log_mul hz.ne' hz'.ne', Nat.cast_ofNat] at hlog
  exact ⟨hz, by linarith only [hlog, log_one_minus (by positivity) hb]⟩

def lc (x y : ℂ) (u v : ℝ) := Real.log ‖x*rot u-y*rot v‖

lemma norm_diff (x y : ℂ) (u v : ℝ) :
    ‖x*rot u - y*rot v‖ = ‖x*rot (u-v) - y‖ := by
  have ht : (x*rot (u-v) - y)*rot v = x*rot u - y*rot v := by
    rw [rot_sub]
    have := rot_ne v
    field_simp
  rw [← ht, norm_mul, rot_norm, mul_one]

def cost (R p u : ℝ) := p * (u^2/2 + 4*R*u^4)

lemma phase_bound {R p u v : ℝ} (hp : 0 ≤ p) (hR : p ≤ R)
    (hu : R*u^2 ≤ 1/16) (hv : R*v^2 ≤ 1/16) :
    p*(u-v)^2 ≤ 1/2 := by
  have h₁ := mul_le_mul_of_nonneg_right hR (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right hR (sq_nonneg v)
  nlinarith [mul_nonneg hp (sq_nonneg (u+v))]

lemma log_four {x y : ℂ} {u v p R : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < ‖x-y‖) (hp : 0 ≤ p) (he : p * ‖x-y‖^2 = 1)
    (hR : p ≤ R) (hu : R*u^2 ≤ 1/16) (hv : R*v^2 ≤ 1/16) :
    4 * (Real.log ‖x-y‖ - cost R p u - cost R p v) ≤
      lc x y u v + lc x y (-u) v + lc x y u (-v) + lc x y (-u) (-v) := by
  have h₁ := (paired_lower hx hy hd hp he (phase_bound hp hR hu hv)).2
  have hv' : R*(-v)^2 ≤ 1/16 := by simpa using hv
  have h₂ := (paired_lower hx hy hd hp he (phase_bound hp hR hu hv')).2
  unfold lc cost
  simp_rw [norm_diff]
  rw [show -u-v = -(u- -v) by ring, show -u- -v = -(u-v) by ring]
  have hq : 0 ≤ p^2 * (u^2 - v^2)^2 := by positivity
  have he' : 0 ≤ p * (R-p) * (u^4+v^4) :=
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hR)) (by positivity)
  linarith only [h₁,h₂,hq,he']

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical

lemma char_sum {k i j : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (hi : i < k) (hj : j < k) :
    (∑ l ∈ range k, star ((w^l)^i) * ((w^l)^j)) = if i=j then (k:ℂ) else 0 := by
  have hw1 := hw.norm'_eq_one hk.ne'
  have one : star (w^i) * (w^i) = 1 := circle_conj_self _ (by simp [norm_pow,hw1])
  have h (l : ℕ) : star ((w^l)^i)*((w^l)^j) =
      (star (w^i) * (w^j))^l := by
    rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm l i, Nat.mul_comm l j]
  simp_rw [h]
  by_cases hij : i = j
  · subst j; simp only [one]; simp
  rw [if_neg hij]
  have hne : star (w^i) * (w^j) ≠ 1 := by
    intro e
    have h0 : star (w^i) ≠ 0 := left_ne_zero_of_mul_eq_one one
    exact hij (hw.pow_inj hi hj (mul_left_cancel₀ h0 (one.trans e.symm)))
  have hp : (star (w^i) * (w^j))^k = 1 := by
    rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i k, Nat.mul_comm j k,
      pow_mul, pow_mul, hw.pow_eq_one]
    simp
  have he := geom_sum_mul (star (w^i) * (w^j)) k
  rw [hp, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

lemma kernel_parseval {k j : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (hj : j ≤ k) :
    (∑ l ∈ range k, ‖∑ t ∈ range j, (w^l)^t‖^2) = (j:ℝ) * k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  conv_lhs =>
    arg 2
    ext l
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := range k) (t := range j)]
  have h (i : ℕ) (hi : i ∈ range j) :
      (∑ b ∈ range j, ∑ l ∈ range k, star ((w^l)^i) * ((w^l)^b)) = (k:ℂ) := by
    rw [sum_eq_single_of_mem i hi]
    · rw [char_sum hk hw ((mem_range.mp hi).trans_le hj) ((mem_range.mp hi).trans_le hj), if_pos rfl]
    intro b hb hbi
    rw [char_sum hk hw ((mem_range.mp hi).trans_le hj) ((mem_range.mp hb).trans_le hj), if_neg hbi.symm]
  change (∑ i ∈ range j, ∑ b ∈ range j, ∑ l ∈ range k,
    star ((w^l)^i) * ((w^l)^b)) = _
  rw [sum_congr rfl h]
  simp

lemma kernel_one {k : ℕ} {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ 1) (he : z^k=1) :
    (∑ j ∈ range k, ‖∑ t ∈ range j, z^t‖^2) = 2*(k:ℝ) * (‖1-z‖^2)⁻¹ := by
  have h0 : ‖1-z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [← div_eq_mul_inv, eq_div_iff h0, sum_mul]
  have hsum : (∑ j ∈ range k, z^j) = 0 := by
    have h := geom_sum_mul z k
    rw [he,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have h (j : ℕ) :
      ‖∑ t ∈ range j, z^t‖^2 * ‖1-z‖^2 = 2 - 2*(z^j).re := by
    rw [← mul_pow, ← norm_mul, geom_sum_mul_neg, norm_sub_rev, Complex.sq_norm, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
    ring
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← Complex.re_sum, hsum]
  simp
  ring

lemma sum_polynomial (k : ℕ) :
    (∑ j ∈ range k, ((j:ℝ)*k - j^2)) = (k:ℝ)*(k^2-1)/6 := by
  have hj (m : ℕ) : (∑ j ∈ range m, (j:ℝ)) = (m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  have hq (m : ℕ) : (∑ j ∈ range m, (j:ℝ)^2) =
      (m:ℝ)*(m-1)*(2*m-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [sum_sub_distrib, ← sum_mul, hj, hq]
  ring

/-- The regular-polygon reciprocal-square sum, from finite Parseval. -/
lemma polygon_sum {k : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k) :
    (∑ l ∈ range k, (‖1-w^l‖^2)⁻¹) = ((k:ℝ)^2-1)/12 := by
  let S := (range k).erase 0
  have hz : 0 ∈ range k := mem_range.mpr hk
  have h₁ (l : ℕ) (hl : l ∈ S) :
      2*(k:ℝ) * (‖1-w^l‖^2)⁻¹ =
        (∑ j ∈ range k, ‖∑ t ∈ range j, (w^l)^t‖^2) := by
    obtain ⟨hne,hlt⟩ := mem_erase.mp hl
    apply (kernel_one _ (hw.pow_ne_one_of_pos_of_lt hne (mem_range.mp hlt)) _).symm
    · simp [norm_pow,hw.norm'_eq_one hk.ne']
    rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have h₂ (j : ℕ) (hj : j ∈ range k) :
      (∑ l ∈ S, ‖∑ t ∈ range j, (w^l)^t‖^2) = (j:ℝ)*k - j^2 := by
    unfold S
    rw [sum_erase_eq_sub hz, kernel_parseval hk hw (mem_range.mp hj).le]
    simp
  have hk' : 0 < (k:ℝ) := by positivity
  have hm : (∑ l ∈ S, (‖1-w^l‖^2)⁻¹) = ∑ l ∈ range k, (‖1-w^l‖^2)⁻¹ := by
    unfold S
    rw [sum_erase_eq_sub hz]
    simp
  rw [← hm]
  apply mul_left_cancel₀ (show 2*(k:ℝ) ≠ 0 by positivity)
  rw [mul_sum, sum_congr rfl h₁, sum_comm, sum_congr rfl h₂, sum_polynomial]
  ring

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Real Finset
open scoped Classical
variable {k : ℕ}

def coef (u v : ℂ) : ℝ := (‖u-v‖^2)⁻¹
def scale (k : ℕ) : ℝ := ((k:ℝ)^2-1)/12

lemma coef_nonneg (u v : ℂ) : 0 ≤ coef u v := by unfold coef; positivity
lemma coef_comm (u v : ℂ) : coef u v = coef v u := by unfold coef; rw [norm_sub_rev]
lemma coef_mul {x y : ℂ} (h : x ≠ y) : coef x y * ‖x-y‖^2 = 1 :=
  inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))

lemma polygon_log {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k) :
    (∑ l ∈ range k, Real.log ‖1-w^l‖) = Real.log k := by
  cases k with
  | zero => omega
  | succ m =>
    have hne (i : ℕ) (hi : i ∈ range m) : ‖1-w^(i+1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (hw.pow_ne_one_of_pos_of_lt (by omega) (Nat.succ_lt_succ (mem_range.mp hi))).symm)
    rw [sum_range_succ', ← Real.log_prod hne, ← norm_prod, hw.prod_one_sub_pow_eq_order]
    have h : (m:ℂ)+1 = (((m:ℝ)+1 : ℝ):ℂ) := by norm_num
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp

/-- Translate the complete root system to put a prescribed vertex at 1. -/
lemma shift_sum {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z)
    (hpow : ∀ i, (z i)^k = 1) (i : Fin k) (f : ℝ → ℝ) :
    (∑ j, f ‖z i-z j‖) = ∑ l ∈ range k, f ‖1-w^l‖ := by
  let : NeZero k := ⟨hk.ne'⟩
  have h0 : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  have hv (j : Fin k) : ∃ l : Fin k, w^l.val = z j / z i := by
    obtain ⟨l,hl,h⟩ := hw.eq_pow_of_pow_eq_one
      (show (z j / z i)^k=1 by rw [div_pow,hpow,hpow,div_one])
    exact ⟨⟨l,hl⟩,h⟩
  choose e he using hv
  have he' : Function.Injective e := by
    intro j j' h
    apply hi
    apply (div_left_inj' h0).mp
    rw [← he,← he,h]
  let σ := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he')
  rw [← Fin.sum_univ_eq_sum_range (fun l => f ‖1-w^l‖) k]
  apply Fintype.sum_equiv σ
  intro j
  change f ‖z i-z j‖ = f ‖1-w^(e j).val‖
  rw [he, ← div_self h0, ← sub_div, norm_div, hz, div_one]

structure Polygon (k : ℕ) (z : Fin k → ℂ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  inj : Function.Injective z
  logs : ∀ i, (∑ j, Real.log ‖z i-z j‖) = Real.log k
  sums : ∀ i, (∑ j, coef (z i) (z j)) = scale k

lemma polygon_roots {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (σ : Equiv.Perm (Fin k)) :
    Polygon k (fun i => w ^ (σ i).val) := by
  let z : Fin k → ℂ := fun i => w ^ (σ i).val
  have hz : ∀ i, ‖z i‖ = 1 := by simp [z,norm_pow,hw.norm'_eq_one hk.ne']
  have hi : Function.Injective z := by
    intro i j h
    exact σ.injective (Fin.ext (hw.pow_inj (σ i).isLt (σ j).isLt h))
  have hpow : ∀ i, (z i)^k = 1 := by
    intro i
    unfold z
    rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  refine ⟨hz,hi,?_,?_⟩
  · intro i
    exact (shift_sum hk hw hz hi hpow i Real.log).trans (polygon_log hk hw)
  intro i
  exact (shift_sum hk hw hz hi hpow i (fun t => (t^2)⁻¹)).trans (polygon_sum hk hw)

lemma coef_le {z : Fin k → ℂ} (h : Polygon k z) (i j : Fin k) :
    coef (z i) (z j) ≤ scale k := by
  rw [← h.sums i]
  exact single_le_sum (f:=fun j => coef (z i) (z j)) (fun _ _ => coef_nonneg _ _) (mem_univ j)

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical

variable {V : Type}

def arg (s : V → Bool) (i : V) (t : ℝ) : ℝ := if s i then t else -t

def flip [DecidableEq V] (i : V) : Equiv.Perm (V → Bool) :=
  let f : (V → Bool) → (V → Bool) := fun s j => if j=i then !(s j) else s j
  have h : Function.Involutive f := by
    intro s
    funext j
    by_cases hj : j=i <;> simp [f,hj]
  ⟨f,f,h,h⟩

lemma flip_self [DecidableEq V] (s : V → Bool) (i : V) (t : ℝ) :
    arg (flip i s) i t = -arg s i t := by
  change (if (if i=i then !(s i) else s i) then t else -t) = -arg s i t
  cases h : s i <;> simp [arg,h]

lemma flip_other [DecidableEq V] (s : V → Bool) {i j : V} (hne : j ≠ i) (t : ℝ) :
    arg (flip i s) j t = arg s j t := by
  change (if (if j=i then !(s j) else s j) then t else -t) = arg s j t
  simp [arg,hne]

lemma arg_sq (s : V → Bool) (i : V) (t : ℝ) : (arg s i t)^2 = t^2 := by
  unfold arg; split <;> ring

lemma cost_arg (s : V → Bool) (i : V) (R p t : ℝ) :
    cost R p (arg s i t) = cost R p t := by
  unfold cost arg; split <;> ring

lemma edge_average [Fintype V] [DecidableEq V] {x y : ℂ} {u v p R : ℝ} {i j : V} (hij : i ≠ j)
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hd : 0 < ‖x-y‖) (hp : 0 ≤ p) (he : p*‖x-y‖^2=1)
    (hR : p ≤ R) (hu : R*u^2 ≤ 1/16) (hv : R*v^2 ≤ 1/16) :
    (∑ _s : V → Bool, (Real.log ‖x-y‖ - cost R p u - cost R p v)) ≤
      ∑ s : V → Bool, lc x y (arg s i u) (arg s j v) := by
  let f (s : V → Bool) := lc x y (arg s i u) (arg s j v)
  let both := (flip i).trans (flip j)
  have h (s : V → Bool) :
      4 * (Real.log ‖x-y‖ - cost R p u - cost R p v) ≤
        f s + f (flip i s) + f (flip j s) + f (both s) := by
    have hs := log_four hx hy hd hp he hR
      (show R*(arg s i u)^2 ≤ 1/16 by rw [arg_sq]; exact hu)
      (show R*(arg s j v)^2 ≤ 1/16 by rw [arg_sq]; exact hv)
    rw [cost_arg, cost_arg] at hs
    simp only [f,both,Equiv.trans_apply,flip_self,flip_other _ hij,flip_other _ hij.symm]
    exact hs
  have ht := Finset.sum_le_sum (s:=univ) (fun s _ => h s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib,Equiv.sum_comp (flip i) f,Equiv.sum_comp (flip j) f,both.sum_comp f] at ht
  change _ ≤ ∑ s, f s
  linarith only [ht]

lemma of_log_mean {W : Type} [Fintype W] {b : ℝ} {f : W → ℝ}
    (hb : 0 < b) (hf : ∀ i, 0 < f i)
    (h : (∑ _i : W, Real.log b) ≤ ∑ i, Real.log (f i)) :
    (∑ _i : W, b) ≤ ∑ i, f i := by
  have aux (i : W) : b * (Real.log (f i) - Real.log b + 1) ≤ f i := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hf i) hb)
    rw [Real.log_div (hf i).ne' hb.ne'] at hh
    rw [mul_comm, ← le_div_iff₀ hb]
    linarith only [hh]
  have hs := Finset.sum_le_sum (s:=univ) (fun i _ => aux i)
  rw [← Finset.mul_sum, sum_add_distrib, sum_sub_distrib] at hs
  refine le_trans ?_ hs
  calc
    _ = b * ∑ _i : W, (1:ℝ) := by rw [mul_sum]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sub_nonneg.mpr h)) hb.le

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical

abbrev Node (k n : ℕ) := Fin k ×ₗ Fin n
variable {k n : ℕ}

def grp (v : Node k n) : Fin k := (ofLex v).1

def edges (k n : ℕ) : Finset (Node k n × Node k n) :=
  univ.filter (fun e => e.1 < e.2 ∧ grp e.1 ≠ grp e.2)

def raw (z : Node k n → ℂ) : ℝ := ∏ e ∈ edges k n, ‖z e.1-z e.2‖

lemma mem_edges {v w : Node k n} :
    (v,w) ∈ edges k n ↔ v < w ∧ grp v ≠ grp w := by simp [edges]

lemma size_nodes (k n : ℕ) : Fintype.card (Node k n) = k*n :=
  Fintype.card_prod _ _ |>.trans (by simp)

lemma by_parts {M : Type} [AddCommMonoid M] (f : Fin k → M) :
    (∑ v : Node k n, f (grp v)) = n • (∑ i, f i) := by
  have hh := (toLex : Fin k × Fin n ≃ Node k n).sum_comp (fun v => f (grp v))
  rw [← hh,Fintype.sum_prod_type]
  simp [grp, smul_sum]

lemma both_directions (f : Node k n → Node k n → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i j, grp i = grp j → f i j = 0) :
    2 * (∑ e ∈ edges k n, f e.1 e.2) = ∑ i, ∑ j, f i j := by
  rw [edges, Finset.sum_filter, Fintype.sum_prod_type, two_mul]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : grp i = grp j
  · simp [h, hd i j h]
  have hi : i ≠ j := fun e => h (congrArg grp e)
  rcases lt_or_gt_of_ne hi with hij | hij
  · simp [hij, h, not_lt.mpr hij.le]
  simp [hij, Ne.symm h, not_lt.mpr hij.le, hs i j]

lemma half_power (k : ℕ) (hn : Even n) :
    (2:ℝ) * ((k*n^2/2 : ℕ) : ℝ) = (k:ℝ)*n^2 := by
  obtain ⟨m,hm⟩ := hn
  have hdiv : 2 ∣ k*n^2 := dvd_mul_of_dvd_right
    (dvd_pow (show 2 ∣ n from ⟨m,by omega⟩) (by decide : 2 ≠ 0)) _
  exact_mod_cast Nat.mul_div_cancel' hdiv

lemma weighted_rows {z : Fin k → ℂ} (hz : Polygon k z) (u : Node k n → ℝ)
    (i : Node k n) :
    (∑ j : Node k n, cost (scale k) (coef (z (grp i)) (z (grp j))) (u i)) =
      (n:ℝ) * scale k * ((u i)^2/2 + 4 * scale k * (u i)^4) := by
  unfold cost
  rw [← sum_mul, by_parts (n:=n) (fun j => coef (z (grp i)) (z j)), hz.sums, nsmul_eq_mul]

lemma edge_baseline {z : Fin k → ℂ} (hn : Even n)
    (hz : Polygon k z) :
    (∑ e ∈ edges k n, Real.log ‖z (grp e.1) - z (grp e.2)‖) =
      Real.log ((k:ℝ) ^ (k*n^2/2)) := by
  have h := both_directions (k:=k) (n:=n)
    (fun i j => Real.log ‖z (grp i) - z (grp j)‖)
    (fun i j => by rw [norm_sub_rev]) (fun i j h => by simp [h])
  have hrow (i : Node k n) :
      (∑ j : Node k n, Real.log ‖z (grp i) - z (grp j)‖) = (n:ℝ)*Real.log k := by
    rw [by_parts (n:=n) (fun j => Real.log ‖z (grp i)-z j‖), hz.logs, nsmul_eq_mul]
  rw [Real.log_pow]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [h, ← mul_assoc,half_power k hn]
  simp_rw [hrow]
  rw [sum_const,card_univ,size_nodes,nsmul_eq_mul,Nat.cast_mul]
  ring

lemma edge_costs {z : Fin k → ℂ} (hz : Polygon k z) (u : Node k n → ℝ) :
    (∑ e ∈ edges k n, (cost (scale k) (coef (z (grp e.1)) (z (grp e.2))) (u e.1) +
        cost (scale k) (coef (z (grp e.1)) (z (grp e.2))) (u e.2))) =
    ∑ i, (n:ℝ) * scale k * ((u i)^2/2 + 4 * scale k * (u i)^4) := by
  let F (i j : Node k n) := cost (scale k) (coef (z (grp i)) (z (grp j))) (u i)
  have h := both_directions (fun i j => F i j + F j i)
    (fun i j => add_comm _ _) (fun i j h => by simp [F,h,cost,coef])
  have hf (i j : Node k n) : cost (scale k) (coef (z (grp i)) (z (grp j))) (u j) = F j i := by
    unfold F
    rw [coef_comm]
  have hf' :
      (∑ e ∈ edges k n, (cost (scale k) (coef (z (grp e.1)) (z (grp e.2))) (u e.1) +
        cost (scale k) (coef (z (grp e.1)) (z (grp e.2))) (u e.2))) =
      ∑ e ∈ edges k n, (F e.1 e.2 + F e.2 e.1) := by
    apply sum_congr rfl
    intro e _
    rw [hf]
  rw [hf']
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [h]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun i j => F j i), two_mul]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> exact weighted_rows hz u i

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical
variable {k n : ℕ}

def shifted (z : Fin k → ℂ) (u : Node k n → ℝ) (s : Node k n → Bool) (i : Node k n) : ℂ :=
  z (grp i) * rot (arg s i (u i))

lemma shifted_pos {z : Fin k → ℂ} (hz : Polygon k z)
    {u : Node k n → ℝ} (hu : ∀ i, scale k * (u i)^2 ≤ 1/16)
    (s : Node k n → Bool) (e : Node k n × Node k n) (he : e ∈ edges k n) :
    0 < ‖shifted z u s e.1 - shifted z u s e.2‖ := by
  have hne := hz.inj.ne (mem_edges.mp he).2
  unfold shifted
  rw [norm_diff]
  apply (paired_lower (hz.unit _) (hz.unit _) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (coef_nonneg _ _) (coef_mul hne) _).1
  apply phase_bound (coef_nonneg _ _) (coef_le hz _ _)
  · rw [arg_sq]; exact hu _
  rw [arg_sq]; exact hu _

def siteCost (k n : ℕ) (t : ℝ) :=
  (n:ℝ) * scale k * (t^2/2 + 4 * scale k * t^4)

lemma log_mean {z : Fin k → ℂ} (hz : Polygon k z) (heven : Even n)
    {u : Node k n → ℝ} (hu : ∀ i, scale k * (u i)^2 ≤ 1/16) :
    (∑ _s : Node k n → Bool, (Real.log ((k:ℝ)^(k*n^2/2)) - ∑ i, siteCost k n (u i))) ≤
    ∑ s : Node k n → Bool, Real.log (raw (shifted z u s)) := by
  let d (e : Node k n × Node k n) := coef (z (grp e.1)) (z (grp e.2))
  let H (e : Node k n × Node k n) := Real.log ‖z (grp e.1) - z (grp e.2)‖ -
    cost (scale k) (d e) (u e.1) - cost (scale k) (d e) (u e.2)
  have hsum : ∑ e ∈ edges k n, H e =
      Real.log ((k:ℝ)^(k*n^2/2)) - ∑ i, siteCost k n (u i) := by
    unfold H d siteCost
    simp_rw [sub_sub]
    rw [sum_sub_distrib, edge_baseline heven hz, edge_costs hz]
  have hlog (s : Node k n → Bool) : Real.log (raw (shifted z u s)) =
      ∑ e ∈ edges k n, Real.log ‖shifted z u s e.1 - shifted z u s e.2‖ :=
    Real.log_prod (fun e he => (shifted_pos hz hu s e he).ne')
  simp_rw [← hsum, hlog]
  rw [sum_comm, sum_comm (s:=univ) (t:=edges k n)]
  apply sum_le_sum
  intro e he
  have he' := mem_edges.mp he
  have hne := hz.inj.ne he'.2
  exact edge_average he'.1.ne (hz.unit _) (hz.unit _)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (coef_nonneg _ _) (coef_mul hne)
    (coef_le hz _ _) (hu _) (hu _)

def gaussianA (k n : ℕ) (h : ℝ) := (n:ℝ)*scale k*h^2/2

lemma site_eq (k n : ℕ) (h t : ℝ) (hn : 0 < n) :
    Real.log (weight (gaussianA k n h) n t) = -siteCost k n (h*t) := by
  unfold weight gaussianA siteCost
  rw [Real.log_exp]
  field_simp
  ring

lemma sign_mass {z : Fin k → ℂ} (hk : 0 < k) (hn : 0 < n)
    (hz : Polygon k z) (heven : Even n) {h : ℝ} (t : Node k n → ℝ)
    (hu : ∀ i, scale k * (h * t i)^2 ≤ 1/16) :
    (∑ _s : Node k n → Bool,
      (k:ℝ)^(k*n^2/2) * ∏ i, weight (gaussianA k n h) n (t i)) ≤
    ∑ s : Node k n → Bool, raw (shifted z (fun i => h*t i) s) := by
  have hw (i) : 0 < weight (gaussianA k n h) n (t i) := Real.exp_pos _
  have hprod := Finset.prod_pos (s:=univ) (fun i _ => hw i)
  apply of_log_mean (mul_pos (by positivity) hprod)
  · intro s
    exact prod_pos (shifted_pos hz hu s)
  rw [Real.log_mul (by positivity) hprod.ne', Real.log_prod (fun i _ => (hw i).ne')]
  simp_rw [site_eq k n h _ hn, sum_neg_distrib, ← sub_eq_add_neg]
  exact log_mean hz heven hu

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Real Finset
open scoped Classical

variable {k n M D L : ℕ}

def theta (M : ℕ) : ℝ := 2*Real.pi/M
def targetZ (k n M : ℕ) : ℝ :=
  (M:ℝ)/(2*Real.pi*k) * Real.sqrt (24*Real.pi*(k:ℝ)^2/(n*((k:ℝ)^2-1)))

lemma spacing (hk : 0 < k) (hD : 0 < D) (hM : M = k*D) :
    (k:ℝ)*theta M*D = 2*Real.pi := by
  unfold theta
  rw [hM,Nat.cast_mul]
  field_simp

lemma scale_bound (hk : 4 ≤ k) : (k:ℝ)^2/16 ≤ scale k ∧ scale k ≤ (k:ℝ)^2/12 := by
  have hh : (4:ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  constructor <;> nlinarith

lemma grid_hypotheses (hk : 4 ≤ k) (hn : 200000 ≤ n)
    (hD : n^2 ≤ D) (hM : M=k*D) (hL : L = D/16) :
    2*L < D ∧ 0 < gaussianA k n (theta M) ∧
    (∀ j : Fin L, scale k * (theta M*((j.val:ℝ)+1))^2 ≤ 1/16) ∧
    (n:ℝ) ≤ 1000 * (gaussianA k n (theta M) * ((L:ℝ)+1)^2) ∧
    (n:ℝ) ≤ Real.sqrt (Real.pi/gaussianA k n (theta M)) := by
  have hk' : 0 < k := by omega
  have hn' : 0 < n := by omega
  have hnR : (200000:ℝ) ≤ n := by exact_mod_cast hn
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hM' : 0 < M := hM ▸ Nat.mul_pos hk' hD'
  have ht : 0 < theta M := by unfold theta; positivity
  have hkt : 0 < (k:ℝ)*theta M := by positivity
  have hs := spacing hk' hD' hM
  have hb := scale_bound hk
  have hr : 0 < scale k := lt_of_lt_of_le (by positivity) hb.1
  have ha : 0 < gaussianA k n (theta M) := by unfold gaussianA; positivity
  refine ⟨by omega, ha, ?_, ?_, ?_⟩
  · intro j
    have hstep : 16*((j.val:ℝ)+1) ≤ D := by
      exact_mod_cast (show 16*(j.val+1) ≤ D by omega)
    have hu : (k:ℝ)*theta M*((j.val:ℝ)+1) ≤ 1/2 := by
      linarith only [hs, Real.pi_lt_four, mul_le_mul_of_nonneg_left hstep hkt.le]
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hu
    have hg := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (theta M * ((j.val:ℝ)+1)))
    linarith only [hsq,hg]
  · have hstep : (D:ℝ) ≤ 16*((L:ℝ)+1) := by
      exact_mod_cast (show D ≤ 16*(L+1) by omega)
    have hu : 1/4 ≤ (k:ℝ)*theta M*((L:ℝ)+1) := by
      linarith only [hs, Real.pi_gt_three, mul_le_mul_of_nonneg_left hstep hkt.le]
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hu
    have hg := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (theta M * ((L:ℝ)+1)))
    have h₁ : 1 ≤ 1000 * (scale k * (theta M)^2 / 2 * ((L:ℝ)+1)^2) := by
      linarith only [hsq,hg]
    unfold gaussianA
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n)]
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ ha]
    have hDcast : (n:ℝ)^2 ≤ D := by exact_mod_cast hD
    have hu : (k:ℝ)*theta M*(n:ℝ)^2 ≤ 8 := by
      linarith only [hs, Real.pi_lt_four, mul_le_mul_of_nonneg_left hDcast hkt.le]
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hu
    have hg := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (theta M * (n:ℝ)^2))
    have hpin : (3:ℝ) * n ≤ Real.pi * n :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
    unfold gaussianA
    linarith only [hsq, hg,hpin,hnR]

lemma targetZ_eq (hk : 4 ≤ k) (hn : 0 < n) (hM : 0 < M) :
    targetZ k n M = Real.sqrt (Real.pi/gaussianA k n (theta M)) := by
  have hk' : 0 < k := by omega
  have ht : 0 < (k:ℝ)^2-1 := by
    have : (4:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hR : 0 < scale k := by unfold scale; positivity
  have hθ : 0 < theta M := by unfold theta; positivity
  have ha : 0 < gaussianA k n (theta M) := by unfold gaussianA; positivity
  unfold targetZ
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold gaussianA scale theta
  field_simp
  ring

lemma main_scalar (hk : 4 ≤ k) (hn : 200000 ≤ n) (hD : n^2 ≤ D)
    (hM : M = k * D) (hL : L = D/16) :
    Real.exp (-200000*(k:ℝ)) * (targetZ k n M)^(k*n) ≤
    (2 * ∑ j : Fin L, weight (gaussianA k n (theta M)) n ((j.val : ℝ)+1))^(k*n) := by
  have hn' : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hM' : 0 < M := hM ▸ Nat.mul_pos hk' hD'
  obtain ⟨_,ha,_,hcut,hZ⟩ := grid_hypotheses hk hn hD hM hL
  have g := gaussian_mass ha (show (200000:ℝ) ≤ n by exact_mod_cast hn) hcut hZ
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at g
  simp only [← two_mul] at g
  rw [targetZ_eq hk hn' hM']
  have he : Real.exp (-200000*(k:ℝ)) = Real.exp (-200000/n) ^ (k*n) := by
    rw [←Real.exp_nat_mul,Nat.cast_mul]
    congr 1
    field_simp
  rw [he, ←mul_pow]
  exact pow_le_pow_left₀ (by positivity) g _

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical

variable {k n M D L : ℕ}

lemma rot_pow (t : ℝ) (a : ℕ) : rot t ^ a = rot (t*a) := by
  induction a with
  | zero => simp [rot]
  | succ a ih => rw [pow_succ,ih, Nat.cast_succ,mul_add,mul_one,rot_add]

lemma basic_root (hM : 0 < M) : IsPrimitiveRoot (rot (theta M)) M := by
  have h := Complex.isPrimitiveRoot_exp_of_coprime 1 M hM.ne' (Nat.coprime_one_left M)
  unfold rot theta
  convert h using 2
  push_cast
  ring

def slot (a : Fin L) (b : Bool) := if b then L+(a.val+1) else L-(a.val+1)

lemma slot_bound (a : Fin L) (b : Bool) : slot a b ≤ 2*L := by
  unfold slot; split <;> omega

lemma slot_inj {a a' : Fin L} {b b' : Bool} (h : slot a b = slot a' b') :
    a=a' ∧ b=b' := by
  cases b <;> cases b' <;> simp [slot] at h ⊢ <;> omega

def pack (hM : M=k*D) (hL : 2*L < D) (i : Fin k) (a : Fin L) (b : Bool) : Fin M :=
  ⟨i.val*D + slot a b, by
    have h := Nat.mul_le_mul_right D i.isLt
    rw [Nat.succ_mul] at h
    have hh := slot_bound a b
    omega⟩

lemma pack_inj (hM : M=k*D) (hL : 2*L<D) {i i' : Fin k}
    {a a' : Fin L} {b b' : Bool}
    (h : pack hM hL i a b = pack hM hL i' a' b') : i=i' ∧ a=a' ∧ b=b' := by
  have h' : i.val*D + slot a b = i'.val*D + slot a' b' := congrArg Fin.val h
  have hs := slot_bound a b
  have ht := slot_bound a' b'
  have hi : i=i' := by
    rcases lt_trichotomy i.val i'.val with hlt | he | hgt
    · have hle := Nat.mul_le_mul_right D hlt
      rw [Nat.succ_mul] at hle
      omega
    · exact Fin.ext he
    have hle := Nat.mul_le_mul_right D hgt
    rw [Nat.succ_mul] at hle
    omega
  subst i'
  exact ⟨rfl, slot_inj (Nat.add_left_cancel h')⟩

abbrev Codes (k n L : ℕ) :=
  Equiv.Perm (Fin k) × (Node k n → Fin L) × (Node k n → Bool)

def encode (hM : M=k*D) (hL : 2*L<D) (c : Codes k n L) (i : Node k n) : Fin M :=
  pack hM hL (c.1 (grp i)) (c.2.1 i) (c.2.2 i)

lemma encode_inj (hn : 0<n) (hM : M=k*D) (hL : 2*L<D) :
    Function.Injective (encode (n:=n) hM hL) := by
  intro c c' h
  have he (i : Node k n) := pack_inj hM hL (congrFun h i)
  apply Prod.ext
  · apply Equiv.ext
    intro j
    exact (he (toLex (j,⟨0,hn⟩))).1
  exact Prod.ext (funext fun i => (he i).2.1) (funext fun i => (he i).2.2)

lemma slot_cast (a : Fin L) (s : Node k n → Bool) (i : Node k n) (t : ℝ) :
    t*(slot a (s i) : ℝ) = t*L + arg s i (t*((a.val:ℝ)+1)) := by
  cases h : s i
  · simp only [slot,h,arg,Bool.false_eq_true,if_false,
      Nat.cast_sub (show a.val+1≤L by omega),Nat.cast_add,Nat.cast_one]
    ring
  simp [slot,arg,h]
  ring

lemma packed_value (hk : 0<k) (hD : 0<D) (hM : M=k*D) (hL : 2*L<D)
    (σ : Equiv.Perm (Fin k)) (a : Node k n → Fin L) (s : Node k n → Bool)
    (i : Node k n) :
    rot (theta M) ^ (encode hM hL (σ,a,s) i).val =
      rot (theta M * L) * shifted (fun j => rot (theta k) ^ (σ j).val)
        (fun j => theta M * ((a j).val+1:ℝ)) s i := by
  have hD' : theta M * D = theta k := by
    have e := spacing hk hD hM
    unfold theta at e ⊢
    apply (eq_div_iff (show (k:ℝ) ≠ 0 by positivity)).mpr
    linarith only [e]
  change rot (theta M) ^ ((σ (grp i)).val*D + slot (a i) (s i)) =
    rot (theta M * L) * (rot (theta k) ^ (σ (grp i)).val *
      rot (arg s i (theta M*((a i).val+1:ℝ))))
  rw [rot_pow,rot_pow, Nat.cast_add,Nat.cast_mul,mul_add,slot_cast, ← hD',
    ← rot_add,←rot_add]
  congr 1
  ring

lemma raw_packed (hk : 0<k) (hD : 0<D) (hM : M=k*D) (hL : 2*L<D)
    (σ : Equiv.Perm (Fin k)) (a : Node k n → Fin L) (s : Node k n → Bool) :
    raw (fun i => rot (theta M) ^ (encode hM hL (σ,a,s) i).val) =
      raw (shifted (fun j => rot (theta k) ^ (σ j).val)
        (fun j => theta M * ((a j).val+1:ℝ)) s) := by
  unfold raw
  apply prod_congr rfl
  intro e _
  dsimp only
  rw [packed_value hk hD hM hL,packed_value hk hD hM hL,← mul_sub,norm_mul,rot_norm,one_mul]

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical
variable {k n M D L : ℕ}

lemma box_identity (k n L : ℕ) (A : ℝ) (g : Fin L → ℝ) :
    A * (2 * ∑ j, g j)^(k*n) =
      ∑ a : Node k n → Fin L, ∑ _s : Node k n → Bool, A * ∏ i, g (a i) := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, size_nodes,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_sum, ← mul_sum]
  have hp := Fintype.prod_sum (fun (_i : Node k n) (j : Fin L) => g j)
  simp only [prod_const,card_univ,size_nodes] at hp
  rw [←hp,mul_pow]
  ring

lemma one_box (hk : 4 ≤ k) (hn : 200000 ≤ n) (heven : Even n)
    (hD : n^2 ≤ D) (hM : M=k*D) (hL : L=D/16) (hL' : 2*L<D)
    (σ : Equiv.Perm (Fin k)) :
    (k:ℝ)^(k*n^2/2) * (Real.exp (-200000*(k:ℝ)) * (targetZ k n M)^(k*n)) ≤
      ∑ a : Node k n → Fin L, ∑ s : Node k n → Bool,
        raw (fun i => rot (theta M) ^ (encode hM hL' (σ,a,s) i).val) := by
  have hk' : 0 < k := by omega
  have hn' : 0 < n := by omega
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hstep := (grid_hypotheses hk hn hD hM hL).2.2.1
  refine le_trans (mul_le_mul_of_nonneg_left (main_scalar hk hn hD hM hL) (by positivity)) ?_
  rw [box_identity k n L _ (fun j => weight (gaussianA k n (theta M)) n ((j.val:ℝ)+1))]
  apply sum_le_sum
  intro a _
  simp_rw [raw_packed hk' hD' hM hL']
  exact sign_mass hk' hn' (polygon_roots hk' (basic_root hk') σ)
    heven (fun i => ((a i).val:ℝ)+1) (fun i => hstep (a i))

theorem raw_lower (hk : 4 ≤ k) (hn : 200000 ≤ n) (heven : Even n)
    (hD : n^2 ≤ D) (hM : M=k*D) :
    (k.factorial : ℝ) * (k:ℝ)^(k*n^2/2) * Real.exp (-200000*(k:ℝ)) *
        (targetZ k n M)^(k*n) ≤
    ∑ x : Node k n → Fin M, raw (fun i => rot (theta M) ^ (x i).val) := by
  let L := D/16
  have hl := (grid_hypotheses hk hn hD hM (show L=D/16 from rfl)).1
  let Y (x : Node k n → Fin M) := raw (fun i => rot (theta M) ^ (x i).val)
  let F := encode (n:=n) hM hl
  have hF : Function.Injective F := encode_inj (by omega) hM hl
  calc
    _ = ∑ _σ : Equiv.Perm (Fin k),
          (k:ℝ)^(k*n^2/2) * (Real.exp (-200000*(k:ℝ)) * (targetZ k n M)^(k*n)) := by
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ ∑ c : Codes k n L, Y (F c) := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro σ _
      rw [Fintype.sum_prod_type]
      exact one_box hk hn heven hD hM rfl hl σ
    _ = ∑ x ∈ univ.image F, Y x := (sum_image (f:=Y) hF.injOn).symm
    _ ≤ ∑ x, Y x := sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => norm_nonneg _

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset
open scoped Classical

variable {k n M : ℕ}

lemma incident_count (i : Node k n) :
    (univ.filter (fun j : Node k n => grp i ≠ grp j)).card = (k-1)*n := by
  have h := by_parts (k:=k) (n:=n) (fun j => if grp i ≠ j then (1:ℕ) else 0)
  have he : (univ.filter fun j => grp i ≠ j) = univ.erase (grp i) := by
    ext j
    simp [ne_comm]
  rw [←sum_filter,←sum_filter, he] at h
  simpa [card_erase_of_mem, Nat.mul_comm] using h

lemma endpoint_product (f : Node k n → ℂ) :
    (∏ e ∈ edges k n, f e.1 * f e.2) = (∏ i, f i)^((k-1)*n) := by
  rw [prod_mul_distrib, edges, prod_filter, prod_filter, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  conv_lhs =>
    rhs
    rw [prod_comm]
  rw [←prod_mul_distrib,←prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib, ← incident_count i, ←prod_const, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : grp i = grp j
  · simp [h]
  have hne : i ≠ j := fun e => h (congrArg grp e)
  rcases lt_or_gt_of_ne hne with hij | hij
  · simp [hij,h,not_lt.mpr hij.le]
  simp [hij, h, Ne.symm h, not_lt.mpr hij.le]

lemma minus_product (k : ℕ) (even : Even n) :
    (∏ _e ∈ edges k n, (-1:ℂ)) = 1 := by
  have h := endpoint_product (k:=k) (n:=n) (fun _ => Complex.I)
  simp only [Complex.I_mul_I,prod_const,card_univ,size_nodes] at h
  rw [prod_const,h,←pow_mul]
  obtain ⟨m,hm⟩ := even
  rw [show k*n*((k-1)*n) = 4*(k*m*((k-1)*m)) by rw [hm]; ring,
    pow_mul,Complex.I_pow_four,one_pow]

lemma phased_square (even : Even n) (z : Node k n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∏ e ∈ edges k n, (z e.1-z e.2))^2 =
      ((raw z:ℝ):ℂ)^2 * (∏ i, z i)^((k-1)*n) := by
  have h (e : Node k n × Node k n) :
      (z e.1-z e.2)^2 = ((‖z e.1-z e.2‖:ℝ):ℂ)^2 * ((-1)*(z e.1*z e.2)) := by
    rw [chord_sq _ _ (hz _) (hz _)]; ring
  unfold raw
  rw [Complex.ofReal_prod, ←prod_pow, ←prod_pow]
  simp_rw [h]
  rw [prod_mul_distrib,prod_mul_distrib,minus_product k even,one_mul, endpoint_product]

lemma phased_real (even : Even n) (hle : (k-1)*n/2 ≤ M)
    (z : Node k n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hpow : ∀ i, (z i)^M = 1) :
    |((∏ e ∈ edges k n, (z e.1-z e.2)) * ∏ i, (z i)^(M-(k-1)*n/2)).re| = raw z := by
  have hm : (∏ i, z i)^M = 1 := by
    rw [←prod_pow]
    simp [hpow]
  have even' : 2 ∣ (k-1)*n := dvd_mul_of_dvd_right (even_iff_two_dvd.mp even) _
  have hsq : ((∏ e ∈ edges k n, (z e.1-z e.2)) * ∏ i, (z i)^(M-(k-1)*n/2))^2 =
      ((raw z:ℝ):ℂ)^2 := by
    rw [mul_pow,phased_square even z hz,prod_pow,←pow_mul,mul_assoc,←pow_add,
      show (k-1)*n + (M-(k-1)*n/2)*2 = M*2 by omega,pow_mul,hm,one_pow,mul_one]
  have hnon : 0 ≤ raw z := prod_nonneg fun _ _ => norm_nonneg _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · rw [h,Complex.ofReal_re,abs_of_nonneg hnon]
  rw [h, Complex.neg_re, Complex.ofReal_re,abs_neg,abs_of_nonneg hnon]

end ATEnergy
end

noncomputable section
namespace ATEnergy
open Finset MvPolynomial OMA.S_mo_468040
open scoped Classical

variable {k n M : ℕ}

lemma edge_set_formula (k n : ℕ) :
    (univ.filter (fun e : Node k n × Node k n =>
      e.1 < e.2 ∧ (completeMultipartite k n).Adj e.1 e.2)) = edges k n := by
  ext e
  rw [edges,Finset.mem_filter,Finset.mem_filter]
  simp only [mem_univ,true_and,completeMultipartite,SimpleGraph.fromRel_adj,grp]
  constructor
  · rintro ⟨hlt,_,h|h⟩
    · exact ⟨hlt,h⟩
    exact ⟨hlt,Ne.symm h⟩
  rintro ⟨hlt,h⟩
  exact ⟨hlt,hlt.ne,Or.inl h⟩

lemma grid_value (even : Even n) (hle : (k-1)*n/2 ≤ M)
    (z : Node k n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hpow : ∀ i, (z i)^M = 1) :
    |((graphPolynomial (completeMultipartite k n)).eval₂ (Int.castRingHom ℂ) z *
      ∏ i, (z i)^(M-(k-1)*n/2)).re| = raw z := by
  rw [graphPolynomial, edge_set_formula, eval₂_prod]
  simp_rw [eval₂_sub, eval₂_X]
  exact phased_real even hle z hz hpow

/-- In fact the Gaussian lower bound needs no restriction of k by n. -/
theorem gaussian_lower (k n : ℕ) (hk : 4 ≤ k) (hn : 200000 ≤ n) (he : Even n) :
    let M := (k*n)^2 + k*n
    let z := Complex.exp (Complex.I * (2*Real.pi/M : ℝ))
    let f := fun x : (Fin k ×ₗ Fin n) → Fin M =>
      ((graphPolynomial (completeMultipartite k n)).eval₂ (Int.castRingHom ℂ)
        (fun i => z ^ (x i).val) * ∏ i, (z ^ (x i).val) ^ (M - (k-1)*n/2)).re
    let B := (k.factorial : ℝ) * (k:ℝ)^(k*n^2/2)
    let Z := (M:ℝ)/(2*Real.pi*k) *
      Real.sqrt (24*Real.pi*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
    B * Real.exp (-200000*(k:ℝ)) * Z^(k*n) ≤ ∑ x, |f x| := by
  intro M z f B Z
  let D := n * (k*n+1)
  have hM : M=k*D := by unfold M D; ring
  have hn' : 0<n := by omega
  have hk' : 0<k := by omega
  have hD : n^2 ≤ D := by
    unfold D
    rw [pow_two]
    apply Nat.mul_le_mul_left
    exact le_trans (show n ≤ k*n by simpa using Nat.mul_le_mul_right n hk')
      (Nat.le_add_right _ _)
  have hM' : 0 < M := by unfold M; positivity
  have hL : (k-1)*n/2 ≤ M := by
    have := Nat.mul_le_mul_right n (Nat.sub_le k 1)
    unfold M
    omega
  have hz : IsPrimitiveRoot z M := basic_root hM'
  refine le_trans (raw_lower hk hn he hD hM) ?_
  apply Finset.sum_le_sum
  intro x _
  have heq := grid_value he hL (fun i => z ^ (x i).val)
    (fun i => by simp [norm_pow,hz.norm'_eq_one hM'.ne'])
    (fun i => by rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow])
  exact heq.symm.le

end ATEnergy
end

theorem OMA.solution : OMA.R_mo_468040_R2_H3_R1.H2 := by
  intro k n hk _ he hlarge _
  exact ATEnergy.gaussian_lower k n hk (by omega) he
