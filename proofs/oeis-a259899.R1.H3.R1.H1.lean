import OMAReductions.R_oeis_a259899_R1_H3_R1
import Mathlib

-- Credit: @remuonageru

/-!
## Enclosing the mode of the Dyck height density

Put y = x². The functions D, B and C are the density derivative in x
and its next two derivatives in y. Poisson summation controls small x.
A geometric remainder after two terms bounds the central range.
-/

open OMA.S_oeis_a259899 Real Filter Set
open scoped Topology

namespace DyckMode
noncomputable section

def w (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2
def term (p : ℕ) (y : ℝ) (j : ℕ) : ℝ := (w j)^p * exp (-(w j * y))
def mom (p : ℕ) (y : ℝ) := ∑' j : ℕ, term p y j
def D (y : ℝ) := -4*y^2*mom 3 y + 12*y*mom 2 y - 3*mom 1 y
def B (y : ℝ) := 4*y^2*mom 4 y - 20*y*mom 3 y + 15*mom 2 y
def C (y : ℝ) := -4*y^2*mom 5 y + 28*y*mom 4 y - 35*mom 3 y

/-- Every moment is dominated by a polynomial times a geometric progression. -/
lemma sm (p : ℕ) {y : ℝ} (hy : 0 < y) : Summable (term p y) := by
  have h : Summable (fun j : ℕ => ((j:ℝ)+1)^(2*p) * exp (-y*((j:ℝ)+1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul (2*p) hy)
  apply h.of_nonneg_of_le
  · intro j
    unfold term w
    positivity
  intro j
  unfold term w
  rw [← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hle : (j:ℝ) + 1 ≤ ((j:ℝ) + 1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  linarith [mul_le_mul_of_nonneg_right hle hy.le]

/-- On the half-line above y/2 a single summable majorant controls all the derivatives. -/
lemma dm (p : ℕ) {y : ℝ} (hy : 0 < y) : HasDerivAt (mom p) (-mom (p+1) y) y := by
  have hmem : y ∈ Ioi (y / 2) := by exact mem_Ioi.mpr (by linarith)
  have hd (j : ℕ) (z : ℝ) (_hz : z ∈ Ioi (y/2)) :
      HasDerivAt (fun t => term p t j) (-term (p+1) z j) z := by
    unfold term
    convert! (((hasDerivAt_id' z).const_mul (w j)).neg.exp.const_mul ((w j)^p)) using 1
    rw [pow_succ, Pi.neg_apply]
    ring
  have hb (j : ℕ) (z : ℝ) (hz : z ∈ Ioi (y/2)) :
      ‖-term (p+1) z j‖ ≤ term (p+1) (y/2) j := by
    have hw : 0 ≤ w j := sq_nonneg _
    unfold term
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (mem_Ioi.mp hz).le hw)))
      (pow_nonneg hw _)
  simpa only [mom, tsum_neg] using!
    hasDerivAt_tsum_of_isPreconnected (g := fun j t => term p t j)
      (g' := fun j t => -term (p+1) t j) (sm (p+1) (half_pos hy))
      isOpen_Ioi isPreconnected_Ioi hd hb hmem (sm p hy) hmem

lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = x * (2 * x^2 * mom 2 (x^2) - 3 * mom 1 (x^2)) := by
  have hp : 0 < x^2 := by positivity
  unfold heightDensity mom
  rw [← (sm 2 hp).tsum_mul_left (2*x^2), ← (sm 1 hp).tsum_mul_left 3,
    ← ((sm 2 hp).mul_left (2*x^2)).tsum_sub ((sm 1 hp).mul_left 3)]
  apply congrArg (x * ·)
  apply tsum_congr
  intro j
  unfold term w
  ring

lemma dD {y : ℝ} (hy : 0 < y) : HasDerivAt D (B y) y := by
  have h := hasDerivAt_id' y
  unfold D B
  convert! ((((h.pow 2).const_mul (-4)).mul (dm 3 hy)).add
    ((h.const_mul 12).mul (dm 2 hy))).sub ((dm 1 hy).const_mul 3) using 1
  norm_num
  ring

lemma dB {y : ℝ} (hy : 0 < y) : HasDerivAt B (C y) y := by
  have h := hasDerivAt_id' y
  unfold B C
  convert! ((((h.pow 2).const_mul 4).mul (dm 4 hy)).sub
    ((h.const_mul 20).mul (dm 3 hy))).add ((dm 2 hy).const_mul 15) using 1
  norm_num
  ring

lemma dH {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity (D (x^2)) x := by
  have h := hasDerivAt_id' x
  have hs := h.pow 2
  have hm (p : ℕ) := (dm p (show 0 < x^2 by positivity)).comp x (h := fun z : ℝ => z^2) hs
  have hd := h.mul (((hs.const_mul 2).mul (hm 2)).sub ((hm 1).const_mul 3))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun z =>
    z * (2 * z^2 * mom 2 (z^2) - 3 * mom 1 (z^2))) ?_ ?_
  · unfold D
    convert! hd using 1
    norm_num [Function.comp_def, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    ring
  · filter_upwards [lt_mem_nhds hx] with z hz using density_eq hz

lemma ddH {x : ℝ} (hx : 0 < x) : deriv (deriv heightDensity) x = 2*x*B (x^2) := by
  have h : HasDerivAt (fun z => D (z^2)) (2*x*B (x^2)) x := by
    convert! (dD (show 0 < x^2 by positivity)).comp x (h := fun z : ℝ => z^2) ((hasDerivAt_id' x).pow 2) using 1
    norm_num
    ring
  apply (h.congr_of_eventuallyEq (f₁ := deriv heightDensity) ?_).deriv
  filter_upwards [lt_mem_nhds hx] with z hz using (dH hz).deriv

lemma dddH {x : ℝ} (hx : 0 < x) : deriv (deriv (deriv heightDensity)) x =
    2*B (x^2) + 4*x^2*C (x^2) := by
  have h := hasDerivAt_id' x
  have hd : HasDerivAt (fun z => 2*z*B (z^2)) (2*B (x^2) + 4*x^2*C (x^2)) x := by
    convert! (h.const_mul 2).mul ((dB (show 0 < x^2 by positivity)).comp x (h := fun z : ℝ => z^2) (h.pow 2)) using 1
    norm_num [Function.comp_def, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    ring
  apply (hd.congr_of_eventuallyEq (f₁ := deriv (deriv heightDensity)) ?_).deriv
  filter_upwards [lt_mem_nhds hx] with z hz using ddH hz

/-- At index 2 and beyond, the next square is at most twice the previous one,
while its gap is at least seven. This gives a common ratio bound for p ≤ 5. -/
private lemma term_halves (p : ℕ) (hp : p ≤ 5) {y : ℝ} (hy : 3/2 ≤ y) (j : ℕ) :
    term p y (j+3) ≤ (1/2 : ℝ) * term p y (j+2) := by
  have hpos : 0 ≤ w (j+2) := sq_nonneg _
  have hpos' : 0 ≤ w (j+3) := sq_nonneg _
  have hs : w (j+3) ≤ 2 * w (j+2) := by
    unfold w
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ht : 7 ≤ w (j+3) - w (j+2) := by
    unfold w
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hw : w (j+3)^p ≤ 32 * w (j+2)^p := by
    calc
      _ ≤ (2 * w (j+2))^p := pow_le_pow_left₀ hpos' hs p
      _ = 2^p * w (j+2)^p := mul_pow _ _ _
      _ ≤ (2:ℝ)^5 * w (j+2)^p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hp) (pow_nonneg hpos p)
      _ = _ := by norm_num
  have hex : 64 ≤ exp (w (j+3)*y - w (j+2)*y) := by
    calc
      (64:ℝ) = 2^(6:ℕ) := by norm_num
      _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = exp ((6:ℕ) * (1:ℝ)) := (Real.exp_nat_mul 1 6).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        push_cast
        nlinarith [mul_le_mul ht hy (by norm_num) (by linarith)])
  have hc : 64 * exp (-(w (j+3)*y)) ≤ exp (-(w (j+2)*y)) := by
    have h := mul_le_mul_of_nonneg_right hex (Real.exp_pos (-(w (j+3)*y))).le
    rw [← Real.exp_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub] at h
    exact h
  unfold term
  calc
    _ ≤ 32 * w (j+2)^p * exp (-(w (j+3)*y)) :=
      mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ = (1/2 : ℝ) * w (j+2)^p * (64 * exp (-(w (j+3)*y))) := by ring
    _ ≤ (1/2 : ℝ) * w (j+2)^p * exp (-(w (j+2)*y)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

lemma boundMom (p : ℕ) (hp : p ≤ 5) {y : ℝ} (hy : 3/2 ≤ y) :
    1 + (4:ℝ)^p * exp (-3*y) ≤ exp y * mom p y ∧
    exp y * mom p y ≤ 1 + (4:ℝ)^p * exp (-3*y) + 2 * 9^p * exp (-8*y) := by
  have hs := sm p (show 0 < y by linarith)
  have ht : Summable (fun j : ℕ => term p y (j+2)) := (summable_nat_add_iff 2).mpr hs
  have hnext := ((summable_nat_add_iff 1).mpr ht).tsum_le_tsum
    (fun j => term_halves p hp hy j) (ht.mul_left (1/2 : ℝ))
  rw [ht.tsum_mul_left] at hnext
  have hub : (∑' j : ℕ, term p y (j+2)) ≤ 2 * term p y 2 := by
    have he := ht.tsum_eq_zero_add
    change (∑' j : ℕ, term p y (j+2)) = term p y 2 + ∑' j : ℕ, term p y (j+3) at he
    change (∑' j : ℕ, term p y (j+3)) ≤ (1/2:ℝ) * (∑' j : ℕ, term p y (j+2)) at hnext
    linarith
  have hlo : 0 ≤ (∑' j : ℕ, term p y (j+2)) := by
    apply tsum_nonneg
    intro j
    unfold term w
    positivity
  have hshift (j : ℕ) :
      exp y * term p y j = w j ^ p * exp ((1 - w j) * y) := by
    unfold term
    rw [mul_left_comm, ← Real.exp_add, sub_mul, one_mul, sub_eq_add_neg]
  have htop := mul_le_mul_of_nonneg_left hub (Real.exp_pos y).le
  rw [mul_left_comm, hshift] at htop
  unfold mom
  rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    mul_add, mul_add, hshift, hshift]
  norm_num [w] at htop ⊢
  constructor
  · exact mul_nonneg (Real.exp_pos y).le hlo
  · linarith


/- Poisson summation for the even Gaussian. Twice differentiating the
identity for x θ(x) gives the modular transformation of the density. -/
private def theta (x : ℝ) := 1 + 2 * mom 0 (x^2)

private lemma theta_sum {x : ℝ} (hx : 0 < x) :
    (∑' n : ℤ, exp (-(x^2) * (n : ℝ)^2)) = theta x := by
  let f : ℤ → ℝ := fun n => exp (-(x^2) * (n : ℝ)^2)
  have he : Function.Even f := by intro n; simp [f]
  have hterm : ∀ n : ℕ, term 0 (x^2) n = f (↑(n+1 : ℕ)) := by
    intro n
    simp [term, w, f, mul_comm]
  have hs : Summable (fun n : ℕ => f n) :=
    (summable_nat_add_iff 1).mp ((sm 0 (sq_pos_of_pos hx)).congr hterm)
  have hsi : Summable f :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hs, hs.congr (fun n => (he _).symm)⟩
  change (∑' n : ℤ, f n) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hsi,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f n), two_nsmul]
  have hf : f 0 = 1 := by simp [f]
  rw [hf, theta, mom, two_mul]
  simp_rw [hterm]

private lemma poisson_scaled {x : ℝ} (hx : 0 < x) :
    x * theta x = √π * theta (π / x) := by
  have hp := Real.tsum_exp_neg_mul_int_sq (a := x^2 / π) (by positivity)
  have hπ := Real.pi_pos
  rw [show -π * (x^2 / π) = -(x^2) by field_simp,
      show -π / (x^2 / π) = -((π / x)^2) by field_simp,
      theta_sum hx, theta_sum (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le] at hp
  rw [hp]
  field_simp

private lemma dRatio (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => c / u) (-(c / x) / x) x := by
  apply ((hasDerivAt_const x c).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv
  field_simp
  ring

private lemma dMomSq (p : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => mom p (u^2)) (-mom (p+1) (x^2) * (2*x)) x := by
  simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    (dm p (sq_pos_of_pos hx)).comp (h := fun u : ℝ => u^2) x ((hasDerivAt_id' x).fun_pow 2)

private lemma dTheta {x : ℝ} (hx : 0 < x) :
    HasDerivAt theta (-4*x*mom 1 (x^2)) x := by
  apply (((dMomSq 0 hx).const_mul 2).const_add 1).congr_deriv
  ring

private def scaledSlope (x : ℝ) := theta x - 4 * x^2 * mom 1 (x^2)
private def dualSlope (x : ℝ) := x^3 * mom 1 (x^2)

private lemma poisson_slope {x : ℝ} (hx : 0 < x) :
    scaledSlope x = 4 * √π / π * dualSlope (π / x) := by
  have hl : HasDerivAt (fun u => u * theta u) (scaledSlope x) x := by
    apply ((hasDerivAt_id' x).fun_mul (dTheta hx)).congr_deriv
    unfold scaledSlope
    ring
  have hr : HasDerivAt (fun u => √π * theta (π / u))
      (4 * √π / π * dualSlope (π / x)) x := by
    have hπ := Real.pi_pos
    apply (((dTheta (div_pos hπ hx)).comp x (dRatio π hx)).const_mul (√π)).congr_deriv
    unfold dualSlope
    field_simp
  apply hl.unique
  apply hr.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with u hu
  exact poisson_scaled hu

private lemma dScaled {x : ℝ} (hx : 0 < x) :
    HasDerivAt scaledSlope (4 * heightDensity x) x := by
  apply ((dTheta hx).fun_sub
    ((((hasDerivAt_id' x).fun_pow 2).const_mul 4).fun_mul (dMomSq 1 hx))).congr_deriv
  rw [density_eq hx]
  norm_num
  ring

private lemma dDual {x : ℝ} (hx : 0 < x) :
    HasDerivAt dualSlope (-(x * heightDensity x)) x := by
  apply (((hasDerivAt_id' x).fun_pow 3).fun_mul (dMomSq 1 hx)).congr_deriv
  rw [density_eq hx]
  norm_num
  ring

lemma inversion {x : ℝ} (hx : 0 < x) :
    heightDensity x = (Real.sqrt Real.pi / x)^3 * heightDensity (Real.pi / x) := by
  have hπ := Real.pi_pos
  have hr := ((dDual (div_pos hπ hx)).comp x (dRatio π hx)).const_mul (4 * √π / π)
  have hi := (dScaled hx).unique (hr.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact poisson_slope hu))
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [hi, div_pow, pow_succ (√π) 2, Real.sq_sqrt hπ.le]
  field_simp

/- The cubic-weighted density decreases beyond √6. In the weighted sum
the coefficient -4 t² + 18 t - 12 is negative for t ≥ 6. -/
private lemma cubic_neg {z : ℝ} (hz : 0 < z) (hbig : 6 ≤ z^2) :
    3 * heightDensity z + z * D (z^2) < 0 := by
  have hy := sq_pos_of_pos hz
  have hw (j : ℕ) : 1 ≤ w j := by
    unfold w
    nlinarith [(Nat.cast_nonneg (α := ℝ) j)]
  have h1 : 0 < mom 1 (z^2) := by
    refine (sm 1 hy).tsum_pos ?_ 0 ?_
    · intro j
      unfold term w
      positivity
    · unfold term w
      positivity
  have h2 : 0 ≤ mom 2 (z^2) := by
    apply tsum_nonneg
    intro j
    unfold term w
    positivity
  have hm : mom 2 (z^2) ≤ mom 3 (z^2) := by
    apply (sm 2 hy).tsum_le_tsum _ (sm 3 hy)
    intro j
    unfold term
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw j) (by decide)) (exp_pos _).le
  have hpoly : 18 * z^2 * mom 2 (z^2) ≤ 4 * (z^2)^2 * mom 3 (z^2) :=
    mul_le_mul (by linarith only [mul_nonneg hy.le (sub_nonneg.mpr hbig), hy]) hm h2 (by positivity)
  rw [density_eq hz, D]
  apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg hz (show
      -4*(z^2)^2*mom 3 (z^2) + 18*z^2*mom 2 (z^2) - 12*mom 1 (z^2) < 0 by
        linarith only [hpoly, h1]))
  ring

lemma small {x : ℝ} (hx : 0 < x) (hx' : x^2 ≤ 3/2) : 0 < D (x^2) := by
  have hπ := Real.pi_pos
  have hz := div_pos hπ hx
  have hbig : 6 ≤ (π / x)^2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hx)]
    nlinarith [Real.pi_gt_three]
  have h := ((dRatio (√π) hx).fun_pow 3).fun_mul
    ((dH hz).comp (h := fun u : ℝ => π / u) x (dRatio π hx))
  have hi := (dH hx).unique (h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact inversion hu))
  rw [hi]
  apply lt_of_lt_of_eq (mul_pos (show 0 < (√π / x)^3 / x by positivity)
    (neg_pos.mpr (cubic_neg hz hbig)))
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

private lemma smallTail {y : ℝ} (lo : 5/2 ≤ y) :
    exp (-3*y) ≤ 1/1000 ∧ exp (-8*y) ≤ 1/100000000 := by
  have h : (271/100 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      _ ≤ (271/100 : ℝ)^7 := by norm_num
      _ ≤ (exp 1)^7 := pow_le_pow_left₀ (by norm_num) h 7
      _ ≤ exp (3*y) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; norm_num; linarith
  · rw [neg_mul, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      _ ≤ (271/100 : ℝ)^20 := by norm_num
      _ ≤ (exp 1)^20 := pow_le_pow_left₀ (by norm_num) h 20
      _ ≤ exp (8*y) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; norm_num; linarith

lemma decreasing {y : ℝ} (lo : 5/2 ≤ y) (hi : y ≤ 11/4) : B y < 0 := by
  have hy : 3/2 ≤ y := by linarith
  have hp : 0 ≤ y := by linarith
  obtain ⟨h3, h8⟩ := smallTail lo
  have h2 : exp y * mom 2 y ≤ 102/100 := by
    linarith only [(boundMom 2 (by decide) hy).2, h3, h8]
  have hm : 1 ≤ exp y * mom 3 y := by
    linarith only [(boundMom 3 (by decide) hy).1, exp_pos (-3*y)]
  have h4 : exp y * mom 4 y ≤ 126/100 := by
    linarith only [(boundMom 4 (by decide) hy).2, h3, h8]
  have hquad : 4*y^2 - 20*y + 15 ≤ -39/4 := by nlinarith
  have hs : y^2 ≤ (11/4)^2 := pow_le_pow_left₀ hp hi 2
  apply neg_of_mul_neg_right _ (exp_pos y).le
  unfold B
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg y),
    mul_le_mul_of_nonneg_left hm hp, h2, hquad, hs]

-- A quadratic lower bound from the tangent inequality at half the
-- displacement handles both the second term and the damped tail.
private lemma midQuad {t r a : ℝ} (ht : t ≤ r) (h : a ≤ exp t) :
    a * ((r-t)/2+1)^2 ≤ exp r := by
  have e := Real.add_one_le_exp ((r-t)/2)
  calc
    _ ≤ exp t * (exp ((r-t)/2))^2 :=
      mul_le_mul h (pow_le_pow_left₀ (by linarith) e 2) (sq_nonneg _) (exp_pos _).le
    _ = _ := by rw [sq,←Real.exp_add,←Real.exp_add];congr 1;ring

private lemma midGrowth : 80 ≤ exp (9/2) ∧ 390 ≤ exp 6 ∧ 150000 ≤ exp 12 := by
  have hi : (2718/1000 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have six : (390:ℝ) ≤ exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num) hi 6
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    linarith
  refine ⟨?_,six,?_⟩
  · have h := pow_le_pow_left₀ (by norm_num) hi 4
    rw [←Real.exp_nat_mul] at h
    have e := mul_le_mul h (Real.add_one_le_exp (1/2)) (by norm_num) (exp_pos _).le
    rw [←Real.exp_add] at e
    norm_num at e ⊢
    linarith
  have h := mul_le_mul six six (by norm_num) (exp_pos _).le
  rw [←Real.exp_add, show (6:ℝ)+6=12 by norm_num] at h
  linarith

set_option maxHeartbeats 900000 in
lemma mid {y : ℝ} (lo : 3/2 ≤ y) (hi : y ≤ 5/2) : 0 < D y := by
  have yp : 0 < y := by linarith
  obtain ⟨a,b,c⟩ := midGrowth
  have tail : (5832*y^2 + 54)*exp (-8*y) ≤ 1/8 := by
    rw [neg_mul, Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have e := midQuad (show (12:ℝ) ≤ 8*y by linarith) c
    nlinarith only [e,lo,sq_nonneg (y-3/2)]
  have lead : 1/8 + 4*(64*y^2-48*y+3)*exp (-3*y) < -4*y^2+12*y-3 := by
    rcases le_total y 2 with s|s
    · have cap : 4*(64*y^2-48*y+3)*exp (-3*y) ≤ 4 := by
        rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
        have e := midQuad (show (9/2:ℝ) ≤ 3*y by linarith) a
        nlinarith only [e,lo,sq_nonneg (y-3/2)]
      nlinarith only [cap,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr s),s]
    have cap : 4*(64*y^2-48*y+3)*exp (-3*y) ≤ 7/4 := by
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      have e := midQuad (show (6:ℝ) ≤ 3*y by linarith) b
      nlinarith only [e,s,sq_nonneg (y-2)]
    nlinarith only [cap,mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr hi),hi]
  apply pos_of_mul_pos_right (a:=exp y) _ (exp_pos _).le
  unfold D
  linarith only [tail,lead,(boundMom 1 (by decide) lo).2,
    mul_le_mul_of_nonneg_left (boundMom 2 (by decide) lo).1 yp.le,
    mul_le_mul_of_nonneg_left (boundMom 3 (by decide) lo).2 (sq_nonneg y)]

lemma large {y : ℝ} (hy : 11/4 ≤ y) : D y < 0 := by
  have yp : 0 < y := by linarith
  have smallTerm (j : ℕ) :
      12*y*term 2 y j ≤ 4*y^2*term 3 y j + (11/4)*term 1 y j := by
    have hw : 1 ≤ w j := by
      unfold w
      nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    have h : 11/4 ≤ y*w j := hy.trans (le_mul_of_one_le_right yp.le hw)
    have a : 12*(y*w j) ≤ 4*(y*w j)^2 + 11/4 := by
      nlinarith [sq_nonneg (y*w j-11/4)]
    have b := mul_le_mul_of_nonneg_right a
      (mul_nonneg (show 0 ≤ w j by linarith) (exp_pos (-(w j*y))).le)
    unfold term
    linarith only [b]
  have p := ((sm 2 yp).mul_left (12*y)).tsum_le_tsum smallTerm
    (((sm 3 yp).mul_left (4*y^2)).add ((sm 1 yp).mul_left (11/4)))
  rw [((sm 3 yp).mul_left (4*y^2)).tsum_add ((sm 1 yp).mul_left (11/4)),
    tsum_mul_left,tsum_mul_left,tsum_mul_left] at p
  have u : 0 < mom 1 y := by
    have t := (boundMom 1 (by decide) (show 3/2 ≤ y by linarith)).1
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) t) (exp_pos _).le
  unfold D
  change 12*y*mom 2 y ≤ 4*y^2*mom 3 y + 11/4*mom 1 y at p
  linarith
/-- The exponential factors in the narrow interval containing the critical point.
Taylor estimates only have to be made at arguments at most 0.04. -/
private lemma exponents {y : ℝ} (h : 2.6799 ≤ y) (k : y ≤ 2.68) :
    0.00032230 ≤ exp (-3*y) ∧ exp (-3*y) ≤ 0.00032242 ∧
    exp (-8*y) ≤ 0.000000001 := by
  have a : 1.04049 ≤ exp 0.0397 := by
    have t := (abs_le.mp (Real.exp_bound (x := 0.0397) (by norm_num) (n := 4) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    linarith
  have b : exp 0.04 ≤ 1.04082 := by
    have t := (abs_le.mp (Real.exp_bound (x := 0.04) (by norm_num) (n := 4) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    linarith
  have h8 : exp 8 = exp 1 ^ 8 := by simp
  have h21 : exp 21 = exp 1 ^ 21 := by simp
  rw [neg_mul, neg_mul, Real.exp_neg, Real.exp_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    have t := Real.exp_le_exp.mpr (show 3*y ≤ 8 + 0.04 by linarith)
    rw [Real.exp_add, h8] at t
    have u := t.trans (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8)
      b (exp_pos _).le (by norm_num))
    linarith only [u]
  · rw [← one_div, div_le_iff₀ (Real.exp_pos _)]
    have t := Real.exp_le_exp.mpr (show 8 + 0.0397 ≤ 3*y by linarith)
    rw [Real.exp_add, h8] at t
    have u := (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
      a (by norm_num) (by positivity)).trans t
    linarith only [u]
  · rw [← one_div, div_le_iff₀ (Real.exp_pos _)]
    have t := Real.exp_le_exp.mpr (show 21 ≤ 8*y by linarith)
    rw [h21] at t
    have u := (pow_le_pow_left₀ (by norm_num) (show (2.71 : ℝ) ≤ exp 1 by
      linarith [exp_one_gt_d9]) 21).trans t
    linarith only [u]

private lemma nearMom (p : ℕ) (hp : p ≤ 5) {y : ℝ} (h : 2.6799 ≤ y) (k : y ≤ 2.68) :
    1 + 4^p * 0.00032230 ≤ exp y * mom p y ∧
    exp y * mom p y ≤ 1 + 4^p * 0.00032242 + 2 * 9^p * 0.000000001 := by
  obtain ⟨a,b,c⟩ := exponents h k
  obtain ⟨l,u⟩ := boundMom p hp (y := y) (by linarith)
  constructor
  · refine le_trans ?_ l
    gcongr
  · refine le_trans u ?_
    gcongr

private lemma signs : 0 < D 2.6799 ∧ D 2.68 < 0 := by
  constructor
  · apply pos_of_mul_pos_right _ (exp_pos 2.6799).le
    unfold D
    linarith only [(nearMom 1 (by decide) le_rfl (by norm_num)).2,
      (nearMom 2 (by decide) le_rfl (show (2.6799 : ℝ) ≤ 2.68 by norm_num)).1,
      (nearMom 3 (by decide) le_rfl (by norm_num)).2]
  · apply neg_of_mul_neg_right _ (exp_pos 2.68).le
    unfold D
    linarith only [(nearMom 1 (by decide) (by norm_num) le_rfl).1,
      (nearMom 2 (by decide) (by norm_num) le_rfl).2,
      (nearMom 3 (by decide) (by norm_num) le_rfl).1]
private lemma ratio {y : ℝ} (h : 2.6799 ≤ y) (k : y ≤ 2.68) :
    -0.859 ≤ C y / B y ∧ C y / B y ≤ -0.852 := by
  -- Scale all moments by the same positive factor before enclosing them.
  have yh : 0 ≤ y := by linarith
  have hh := pow_le_pow_left₀ (by norm_num) h 2
  have kk := pow_le_pow_left₀ yh k 2
  have m2 := nearMom 2 (by decide) h k
  have m3 := nearMom 3 (by decide) h k
  have m4 := nearMom 4 (by decide) h k
  have m5 := nearMom 5 (by decide) h k
  have m3p : 0 ≤ exp y * mom 3 y := by linarith only [m3.1]
  have m4p : 0 ≤ exp y * mom 4 y := by linarith only [m4.1]
  have m5p : 0 ≤ exp y * mom 5 y := by linarith only [m5.1]
  have bl : -8.54 ≤ exp y * B y := by
    unfold B
    linarith only [mul_le_mul hh m4.1 (by norm_num) (sq_nonneg y),
      mul_le_mul k m3.2 m3p (by norm_num), m2.1]
  have bu : exp y * B y ≤ -8.52 := by
    unfold B
    linarith only [mul_le_mul kk m4.2 m4p (by norm_num),
      mul_le_mul h m3.1 (by norm_num) yh, m2.2]
  have cl : 7.28 ≤ exp y * C y := by
    unfold C
    linarith only [mul_le_mul kk m5.2 m5p (by norm_num),
      mul_le_mul h m4.1 (by norm_num) yh, m3.2]
  have cu : exp y * C y ≤ 7.31 := by
    unfold C
    linarith only [mul_le_mul hh m5.1 (by norm_num) (sq_nonneg y),
      mul_le_mul k m4.2 m4p (by norm_num), m3.1]
  have neg : exp y * B y < 0 := by linarith only [bu]
  rw [← mul_div_mul_left (C y) (B y) (exp_pos y).ne',
    le_div_iff_of_neg neg, div_le_iff_of_neg neg]
  constructor <;> linarith only [bu,bl,cu,cl]

private lemma intercept {y : ℝ} (h : 2.6799 ≤ y) (k : y ≤ 2.68) :
    359/100 ≤ (17*y + (y-2)*(1 + 2*y*(C y / B y))) / 12 ∧
    (17*y + (y-2)*(1 + 2*y*(C y / B y))) / 12 ≤ 360/100 := by
  obtain ⟨l,u⟩ := ratio h k
  have h1 : -3.61 ≤ 1 + 2*y*(C y / B y) := by
    nlinarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ y by linarith), k]
  have h2 : 1 + 2*y*(C y / B y) ≤ -3.56 := by
    nlinarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ y by linarith), h]
  have p : 0 ≤ y - 2 := by linarith
  constructor
  · linarith only [h,k,mul_le_mul_of_nonneg_left h1 p]
  · linarith only [h,k,mul_le_mul_of_nonneg_left h2 p]
private lemma maximum {K : ℝ} (hp : 0 < K) (hK : K^2 ∈ Icc (5/2 : ℝ) (11/4))
    (hz : D (K^2) = 0) : IsMaxOn heightDensity (Ioi 0) K := by
  have hd : StrictAntiOn D (Icc (5/2 : ℝ) (11/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro y hy
      exact (dD (show 0 < y by linarith [hy.1])).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Icc (5/2 : ℝ) (11/4) := interior_subset hy
      rw [(dD (show 0 < y by linarith [hy'.1])).deriv]
      exact decreasing hy'.1 hy'.2
  have hleft : StrictMonoOn heightDensity (Ioc 0 K) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun x hx => (dH hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(dH hx.1).deriv]
      by_cases a : x^2 ≤ 3/2
      · exact small hx.1 a
      by_cases b : x^2 ≤ 5/2
      · exact mid (le_of_not_ge a) b
      have hlt : x^2 < K^2 := pow_lt_pow_left₀ hx.2 hx.1.le (by decide)
      exact hz ▸ hd ⟨le_of_not_ge b, hlt.le.trans hK.2⟩ hK hlt
  have hright : StrictAntiOn heightDensity (Ici K) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun x hx => (dH (hp.trans_le hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx' : K < x := hx
      rw [(dH (hp.trans hx')).deriv]
      by_cases a : 11/4 ≤ x^2
      · exact large a
      have hlt : K^2 < x^2 := pow_lt_pow_left₀ hx' hp.le (by decide)
      exact hz ▸ hd hK ⟨hK.1.trans hlt.le, le_of_not_ge a⟩ hlt
  refine isMaxOn_iff.mpr fun x hx => ?_
  rcases le_total x K with h|h
  · exact hleft.monotoneOn ⟨hx,h⟩ ⟨hp,le_rfl⟩ h
  · exact hright.antitoneOn (mem_Ici.mpr le_rfl) h h

lemma certificate : OMA.R_oeis_a259899_R1_H3_R1.H1 := by
  have hc : ContinuousOn D (Icc 2.6799 2.68) :=
    fun y hy => (dD (show 0 < y by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hz⟩ := intermediate_value_Icc' (by norm_num : (2.6799:ℝ) ≤ 2.68) hc
    (show (0:ℝ) ∈ Icc (D 2.68) (D 2.6799) from ⟨signs.2.le, signs.1.le⟩)
  let K := √y
  have hp : 0 < K := Real.sqrt_pos_of_pos (by linarith [hy.1])
  have hsq : K^2 = y := Real.sq_sqrt (by linarith [hy.1])
  have hK : K^2 ∈ Icc (5/2 : ℝ) (11/4) := by
    constructor <;> linarith [hy.1,hy.2]
  have hn : B (K^2) ≠ 0 := (decreasing hK.1 hK.2).ne
  have hn' : K ≠ 0 := hp.ne'
  refine ⟨K, (17*y + (y-2)*(1 + 2*y*(C y / B y))) / 12, hp,
    maximum hp hK (hsq.symm ▸ hz), ?_, by linarith [hy.1], by linarith [hy.2],
    intercept hy.1 hy.2⟩
  rw [ddH hp, dddH hp, ← hsq]
  field_simp
  ring

end
end DyckMode

theorem OMA.solution : OMA.R_oeis_a259899_R1_H3_R1.H1 := by
  exact DyckMode.certificate
