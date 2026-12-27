import OMAReductions.R_oeis_a161682_R1

-- Credit: @drdedge

/-!
# Cubic discriminants 12p with p congruent to 29 modulo 36

The reduction and the local congruence argument are due to the author of
Left to Solve parent note 599240 and pull request 138879. For the sieve on
cubic discriminants see Belabas and Fouvry, Duke Math. J. 98 (1999), sections
2, 3, 6 and 7. For the Fourier argument see Taniguchi and Thorne,
arXiv:1707.01850, section 4, especially formula (27).

We take X = t^4000 and allow 12N ≤ X. Choose one reduced cubic for each
prime and discard a small cusp. In the remaining region use cubes of side
432 t^984. Restricting to the required discriminant modulo 432 retains
a fraction 1/324 of the coefficient classes. After translation and division
by 432 we have a sieve on cubes of side t^984.

A finite smoothing has Fourier decay beyond q/t^970. The sum of the
absolute remainders over squarefree moduli coprime to 6 up to t^1860,
including the sieve weights, costs at most 1/t of the mass.
Selberg weights up to t^930 then give a bound of
1/(307 log t) times the volume of a cube, allowing for smoothing.
The real volume bound is 153/1000 times 1001X/1000. These constants leave
room for the cusp, small primes and interpolation between successive powers.
-/

namespace Cb

def disc {R : Type} [CommRing R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 + 18 * a * b * c * d - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2

def D {R : Type} [CommRing R] (x : R × R × R × R) : R :=
  disc x.1 x.2.1 x.2.2.1 x.2.2.2

def red {R : Type} [CommRing R] [LinearOrder R] (a b c d : R) : Prop :=
  0 < a ∧ 0 ≤ b*c - 9*a*d ∧ b*c - 9*a*d ≤ b^2 - 3*a*c ∧ b^2 - 3*a*c ≤ c^2 - 3*b*d

noncomputable def rho : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p : ℕ => ((p : ℝ)^2 + p - 1) / p^3)

def P (R : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 5 R).filter Nat.Prime, p

noncomputable def cube (u : ℤ × ℤ × ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Ico u.1 (u.1+L)) ×ˢ (Finset.Ico u.2.1 (u.2.1+L)) ×ˢ
    (Finset.Ico u.2.2.1 (u.2.2.1+L)) ×ˢ (Finset.Ico u.2.2.2 (u.2.2.2+L))

end Cb

/-! ## Reduction by the Hessian -/

namespace Cb
namespace Reduction

lemma posA {a b c d : ℤ} (ha : a ≠ 0) (hp : 0 < disc a b c d) :
    0 < b^2 - 3*a*c := by
  have h : 0 < 4 * (b^2 - 3*a*c)^3 := by
    rw [show 4 * (b^2 - 3*a*c)^3 =
      (2*b^3 - 9*a*b*c + 27*a^2*d)^2 + 27*a^2*disc a b c d by unfold disc; ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by decide)
      (sq_pos_of_ne_zero ha)) hp)
  by_contra! hn
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b^2 - 3*a*c)) hn]

lemma center {A : ℤ} (ha : 0 < A) (B : ℤ) :
    ∃ n : ℤ, -A ≤ B + 2*A*n ∧ B + 2*A*n ≤ A := by
  have h : 0 < 2*A := by omega
  refine ⟨-((B+A) / (2*A)), ?_⟩
  have he := Int.emod_add_mul_ediv (B+A) (2*A)
  have hl := Int.emod_nonneg (B+A) h.ne'
  have hu := Int.emod_lt_of_pos (B+A) h
  constructor <;> linarith

lemma reverse_poly {a b c d : ℤ} (ha : a ≠ 0)
    (hi : ∀ t : ℚ, (a : ℚ)*t^3 + (b : ℚ)*t^2 + (c : ℚ)*t + (d : ℚ) ≠ 0) :
    d ≠ 0 ∧ ∀ t : ℚ, (d : ℚ)*t^3 + (c : ℚ)*t^2 + (b : ℚ)*t + (a : ℚ) ≠ 0 := by
  constructor
  · simpa using hi 0
  intro t ht
  by_cases h0 : t = 0
  · simp [h0, ha] at ht
  apply hi (1/t)
  field_simp
  linear_combination ht

lemma orient {a b c d : ℤ} (ha : a ≠ 0)
    (hl : -(b^2 - 3*a*c) ≤ b*c - 9*a*d)
    (hu : b*c - 9*a*d ≤ b^2 - 3*a*c) (hc : b^2 - 3*a*c ≤ c^2 - 3*b*d) :
    ∃ w x y z : ℤ, red w x y z ∧ disc w x y z = disc a b c d := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases le_total 0 (b*c - 9*a*d) with hs | hs
  · exact ⟨-a,-b,-c,-d,⟨by omega, by linarith only [hs], by linarith only [hu],
      by linarith only [hc]⟩, by unfold disc; ring⟩
  · exact ⟨-a,b,-c,d,⟨by omega, by linarith only [hs], by linarith only [hl],
      by linarith only [hc]⟩, by unfold disc; ring⟩
  · exact ⟨a,b,c,d,⟨h,hs,hu,hc⟩,rfl⟩
  · exact ⟨a,-b,c,-d,⟨h, by linarith only [hs], by linarith only [hl],
      by linarith only [hc]⟩, by unfold disc; ring⟩

end Reduction

/- Minimise the first Hessian coefficient, shear to centre the second, then
compare with the form obtained by interchanging the variables. -/
set_option maxHeartbeats 1000000 in
theorem reduce_form {a b c d : ℤ} (ha : a ≠ 0) (hp : 0 < disc a b c d)
    (hir : ∀ t : ℚ, (a : ℚ) * t ^ 3 + (b : ℚ) * t ^ 2 + (c : ℚ) * t + (d : ℚ) ≠ 0) :
    ∃ w x y z : ℤ, red w x y z ∧ disc w x y z = disc a b c d := by
  let S : ℤ → Prop := fun m => ∃ u v w z : ℤ, u ≠ 0 ∧ disc u v w z = disc a b c d ∧
    (∀ t : ℚ, (u : ℚ)*t^3 + (v : ℚ)*t^2 + (w : ℚ)*t + (z : ℚ) ≠ 0) ∧ v^2 - 3*u*w = m
  have hbd : ∃ k : ℤ, ∀ m, S m → k ≤ m := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u,v,w,z,hu,he,_,rfl⟩
    exact (Reduction.posA hu (he.symm ▸ hp : 0 < disc u v w z)).le
  obtain ⟨_, ⟨u,v,w,z,hu,he,hi,rfl⟩, hmin⟩ := Int.exists_least_of_bdd hbd
    ⟨_, a,b,c,d,ha,rfl,hir,rfl⟩
  have hA := Reduction.posA hu (he.symm ▸ hp : 0 < disc u v w z)
  obtain ⟨n,hl,hh⟩ := Reduction.center hA (v*w - 9*u*z)
  let x := v + 3*u*n
  let y := w + 2*v*n + 3*u*n^2
  let r := z + w*n + v*n^2 + u*n^3
  have eA : x^2 - 3*u*y = v^2 - 3*u*w := by dsimp [x,y]; ring
  have eB : x*y - 9*u*r = v*w - 9*u*z + 2*(v^2 - 3*u*w)*n := by dsimp [x,y,r]; ring
  have eD : disc u x y r = disc a b c d := by
    rw [← he]
    dsimp [disc,x,y,r]
    ring
  have hshift : ∀ t : ℚ, (u : ℚ)*t^3 + (x : ℚ)*t^2 + (y : ℚ)*t + (r : ℚ) ≠ 0 := by
    intro t ht
    apply hi (t + (n : ℚ))
    dsimp [x,y,r] at ht
    push_cast at ht
    linear_combination ht
  obtain ⟨hr,hr'⟩ := Reduction.reverse_poly hu hshift
  have hC : x^2 - 3*u*y ≤ y^2 - 3*x*r := by
    rw [eA]
    apply hmin
    exact ⟨r,y,x,u,hr, by rw [← eD]; unfold disc; ring, hr', by ring⟩
  rw [← eD]
  exact Reduction.orient hu (by rw [eA,eB]; exact hl) (by rw [eA,eB]; exact hh) hC

end Cb

/-! ## A slightly larger real region and its volume -/

namespace Cb

def body (X : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | let a := x.1
       let b := x.2.1
       let c := x.2.2.1
       let d := x.2.2.2
       let A := b^2 - 3*a*c
       let B := b*c - 9*a*d
       0 < a ∧ 0 < A ∧ -A ≤ 1000*B ∧ 1000*B ≤ 1001*A ∧
       999*A^2 ≤ 1000*D x ∧ D x ≤ X}

end Cb

namespace Cb

open MeasureTheory Set Function Real
open scoped ENNReal

namespace Arch

-- The variable t is the translated coefficient b. For fixed A, B and t, the
-- discriminant bounds give an interval in the reciprocal of a.
noncomputable def W (Y a A B t : ℝ) : ℝ≥0∞ :=
  if A ∈ Ioc 0 (Y / (999/1000)) ∧ B ∈ Icc (-A/1000) (1001*A/1000) ∧ t^2 < A ∧
      a⁻¹ ∈ Icc ((3*√3/2) * (999/1000) / √(A-t^2)) ((3*√3/2) * (Y/A) / √(A-t^2)) then 1 else 0

lemma W_meas {α : Type} [MeasurableSpace α] (Y : ℝ) {a A B t : α → ℝ}
    (ha : Measurable a) (hA : Measurable A) (hB : Measurable B) (ht : Measurable t) :
    Measurable fun x => W Y (a x) (A x) (B x) (t x) := by
  unfold W
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [mem_Ioc, mem_Icc, ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop

lemma affine {v : ℝ} (hv : 0 < v) (u : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f (u-v*x)) = ENNReal.ofReal (1/v) * ∫⁻ y, f y := by
  have hs : Surjective (fun y => (u-y)/v) := by
    intro x
    exact ⟨u-v*x, by dsimp; field_simp; ring⟩
  have hi : Injective (fun y => (u-y)/v) := by
    intro x y h
    dsimp at h
    exact sub_right_inj.mp ((div_left_inj' hv.ne').mp h)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun y => (u-y)/v)
    (f' := fun _ => -1/v) MeasurableSet.univ
    (fun x _ => (((hasDerivAt_id' x).const_sub u).div_const v).hasDerivWithinAt)
    hi.injOn (fun x => f (u-v*x))
  rw [image_univ, range_eq_univ.mpr hs, Measure.restrict_univ] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun y => by simp [abs_div, abs_of_pos hv, mul_div_cancel₀ _ hv.ne']

lemma double_affine {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ c, ∫⁻ d, f (b^2 - 3*a*c) (b*c - 9*a*d)) =
    ∫⁻ A, ∫⁻ B, ENNReal.ofReal (1/(27*a^2)) * f A B := by
  simp_rw [affine (show 0 < 9*a by positivity) _ (f _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    affine (show 0 < 3*a by positivity) (b^2) (fun A => ∫⁻ B, f A B),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (9*a) * (1 / (3*a)) = 1/(27*a^2) by field_simp; ring]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma triples {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, ∫⁻ d : ℝ, W Y a (b^2 - 3*a*c) (b*c - 9*a*d)
      (b - 3*a*(b*c - 9*a*d)/(2*(b^2 - 3*a*c)))) =
    ∫⁻ A, ∫⁻ B, ∫⁻ t, ENNReal.ofReal (1/(27*a^2)) * W Y a A B t := by
  have h (b : ℝ) := double_affine ha b (fun A B => W Y a A B (b - 3*a*B/(2*A)))
  simp_rw [h]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun A => ?_
    rw [lintegral_lintegral_swap]
    · exact lintegral_congr fun B => lintegral_sub_right_eq_self
        (fun t => ENNReal.ofReal (1/(27*a^2)) * W Y a A B t) (3*a*B/(2*A))
    · apply Measurable.aemeasurable
      simp only [uncurry_def]
      exact measurable_const.mul (W_meas Y (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  · apply Measurable.aemeasurable
    simp only [uncurry_def]
    apply Measurable.lintegral_prod_right
    simp only [uncurry_def]
    exact measurable_const.mul (W_meas Y (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

lemma reorder (Y : ℝ) :
    (∫⁻ a in Ioi (0:ℝ), ∫⁻ A, ∫⁻ B, ∫⁻ t, ENNReal.ofReal (1/(27*a^2)) * W Y a A B t) =
    ∫⁻ A, ∫⁻ B, ∫⁻ t, ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (1/(27*a^2)) * W Y a A B t := by
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun A => ?_
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun B => lintegral_lintegral_swap ?_
      apply Measurable.aemeasurable
      simp only [uncurry_def]
      exact Measurable.mul (by fun_prop) (W_meas Y (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    · apply Measurable.aemeasurable
      simp only [uncurry_def]
      apply Measurable.lintegral_prod_right
      simp only [uncurry_def]
      exact Measurable.mul (by fun_prop) (W_meas Y (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  · apply Measurable.aemeasurable
    simp only [uncurry_def]
    apply Measurable.lintegral_prod_right
    simp only [uncurry_def]
    apply Measurable.lintegral_prod_right
    simp only [uncurry_def]
    exact Measurable.mul (by fun_prop) (W_meas Y (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

lemma measurable_body (X : ℝ) : MeasurableSet (body X) := by
  simp only [body, D, disc, ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop

lemma W_eq_one {X a A B t d : ℝ} (hx : 0 < X) (ha : 0 < a) (hA : 0 < A)
    (hl : -A ≤ 1000*B) (hr : 1000*B ≤ 1001*A) (hd : 999*A^2 ≤ 1000*d) (hX : d ≤ X)
    (he : A - t^2 = 27 * a^2 * d / (4*A^2)) : W (√X) a A B t = 1 := by
  have hp : 0 < d := by nlinarith [sq_pos_of_pos hA]
  have ht : 0 < A-t^2 := by rw [he]; positivity
  have hk : (999/1000*A)^2 ≤ d := by nlinarith [sq_nonneg A]
  have hA' : A ≤ √X / (999/1000) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<999/1000), mul_comm]
    exact le_of_sq_le_sq ((hk.trans hX).trans_eq (sq_sqrt hx.le).symm) (sqrt_nonneg _)
  have hs : 0 < √(A-t^2) := sqrt_pos.2 ht
  have sq : (a⁻¹*√(A-t^2))^2 = (3*√3/2)^2 * d / A^2 := by
    rw [mul_pow, sq_sqrt ht.le, he, div_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
    ring
  refine if_pos ⟨⟨hA,hA'⟩, ⟨by linarith, by linarith⟩, sub_pos.mp ht, ?_, ?_⟩
  · rw [div_le_iff₀ hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq, le_div_iff₀ (sq_pos_of_pos hA), mul_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
  · rw [le_div_iff₀ hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq, mul_pow, div_pow (√X), sq_sqrt hx.le, ← mul_div_assoc]
    gcongr

set_option maxHeartbeats 800000 in
lemma W_body {X a b c d : ℝ} (hx : 0 < X) (h : (a,b,c,d) ∈ body X) :
    W (√X) a (b^2 - 3*a*c) (b*c - 9*a*d)
      (b - 3*a*(b*c - 9*a*d)/(2*(b^2 - 3*a*c))) = 1 := by
  rcases h with ⟨ha,hA,hl,hr,hd,hX⟩
  apply W_eq_one hx ha hA hl hr hd hX
  simp only [D, disc]
  change 0 < b^2 - 3*a*c at hA
  field_simp
  ring

lemma volume_to_W {X : ℝ} (hx : 0 < X) :
    volume (body X) ≤
      ∫⁻ A, ∫⁻ B, ∫⁻ t, ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (1/(27*a^2)) * W (√X) a A B t := by
  rw [← lintegral_indicator_one (measurable_body X), ← reorder]
  refine le_trans (lintegral_prod_le (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ × ℝ))) _) ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ Ioi (0:ℝ)
  · rw [Set.indicator_of_mem ha, ← triples ha]
    refine le_trans (lintegral_prod_le (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (ℝ × ℝ))) _) (lintegral_mono fun b => ?_)
    refine le_trans (lintegral_prod_le (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) _) (lintegral_mono fun c => lintegral_mono fun d => ?_)
    by_cases h : (a,b,c,d) ∈ body X
    · rw [Set.indicator_of_mem h, Pi.one_apply, W_body hx h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  · have hz (x : ℝ × ℝ × ℝ) : (a,x) ∉ body X := fun h => ha h.1
    simp [ha,hz]

-- Inversion cancels the inverse square in the Jacobian. A sine substitution
-- then absorbs the factor coming from the two endpoints in t.
lemma inv_interval (l u : ℝ) :
    (∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (1/(27*a^2)) *
        (if a⁻¹ ∈ Icc l u then 1 else 0)) ≤
    ENNReal.ofReal (1/27) * ENNReal.ofReal (u-l) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ)) (f := fun a => a⁻¹)
    (f' := fun a => -(a^2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt)
    inv_injective.injOn ((Icc l u).indicator fun _ => ENNReal.ofReal (1/27))
  rw [← Real.volume_Icc, ← lintegral_indicator_const measurableSet_Icc]
  refine le_trans ?_ (setLIntegral_le_lintegral ((fun a : ℝ => a⁻¹) '' Ioi 0) _)
  rw [h]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi ?_)
  intro a ha
  simp only [indicator_apply, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg a)]
  by_cases hp : a⁻¹ ∈ Icc l u
  · simp only [if_pos hp, mul_one, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a^2)⁻¹)]
    congr 1
    ring
  · simp [hp]

lemma restrict_le {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ≥0∞}
    (hz : ∀ x, x ∉ s → f x = 0) (hb : ∀ x ∈ s, f x ≤ g x) :
    (∫⁻ x, f x) ≤ ∫⁻ x in s, g x := by
  rw [← lintegral_indicator hs]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]; exact hb x hx
  · rw [indicator_of_notMem hx, hz x hx]

lemma sine {A : ℝ} (hA : 0 < A) (k : ℝ) (f : ℝ → ℝ≥0∞)
    (hz : ∀ t, ¬t^2 < A → f t = 0)
    (hb : ∀ t, t^2 < A → f t ≤ ENNReal.ofReal (k / √(A-t^2))) :
    (∫⁻ t, f t) ≤ ENNReal.ofReal k * ENNReal.ofReal π := by
  let φ := fun y => √A * sin y
  let I := Ioo (-(π/2)) (π/2)
  have hs : 0 < √A := sqrt_pos.2 hA
  have hi : InjOn φ I := by
    intro x hx y hy hxy
    apply injOn_sin (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    exact mul_left_cancel₀ hs.ne' hxy
  have hc : {t : ℝ | t^2 < A} ⊆ φ '' I := by
    intro t ht
    change t^2 < A at ht
    have hu := lt_sqrt_of_sq_lt ht
    have hl := lt_sqrt_of_sq_lt (show (-t)^2 < A by simpa)
    exact ⟨arcsin (t/√A),
      ⟨neg_pi_div_two_lt_arcsin.mpr ((lt_div_iff₀ hs).mpr (by linarith)),
       arcsin_lt_pi_div_two.mpr ((div_lt_iff₀ hs).mpr (by linarith))⟩,
      by unfold φ; rw [sin_arcsin ((le_div_iff₀ hs).mpr (by linarith))
        ((div_le_iff₀ hs).mpr (by linarith)), mul_div_cancel₀ _ hs.ne']⟩
  refine le_trans (restrict_le (s := {t : ℝ | t^2 < A}) (measurableSet_lt (by fun_prop)
      measurable_const) hz (g := f) (fun _ _ => le_rfl)) ?_
  refine le_trans (lintegral_mono_set hc) ?_
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun y => √A * cos y)
    measurableSet_Ioo (fun y _ => ((hasDerivAt_sin y).const_mul _).hasDerivWithinAt) hi]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo (g := fun _ => ENNReal.ofReal k) ?_) ?_
  · intro y hy
    have hc' := mul_pos hs (cos_pos_of_mem_Ioo hy)
    have he : A - (φ y)^2 = (√A * cos y)^2 := by
      unfold φ
      rw [mul_pow, mul_pow, sq_sqrt hA.le]
      linear_combination -A * (sin_sq_add_cos_sq y)
    have ht : (φ y)^2 < A := sub_pos.mp (he.symm ▸ sq_pos_of_pos hc')
    refine le_trans (mul_le_mul_right (hb _ ht) _) ?_
    rw [abs_of_pos hc', he, Real.sqrt_sq hc'.le, ← ENNReal.ofReal_mul hc'.le,
      mul_div_cancel₀ _ hc'.ne']
  · rw [setLIntegral_const, Real.volume_Ioo, show π/2 - -(π/2) = π by ring]

lemma angles {Y A B : ℝ} (hA : A ∈ Ioc 0 (Y / (999/1000)))
    (hB : B ∈ Icc (-A/1000) (1001*A/1000)) :
    (∫⁻ t, ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (1/(27*a^2)) * W Y a A B t) ≤
      ENNReal.ofReal (√3 / 18 * (Y/A - 999/1000)) * ENNReal.ofReal π := by
  refine sine hA.1 _ _ (fun t ht => by simp [W, ht]) ?_
  intro t ht
  simp only [W, hA, hB, ht, true_and]
  refine le_trans (inv_interval _ _) ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/27)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma interval_B {Y A : ℝ} (hA : A ∈ Ioc 0 (Y / (999/1000))) :
    (∫⁻ B, ∫⁻ t, ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (1/(27*a^2)) * W Y a A B t) ≤
    ENNReal.ofReal ((501/500 * π * √3 / 18) * (Y - 999/1000*A)) := by
  refine le_trans (restrict_le (s := Icc (-A/1000) (1001*A/1000)) measurableSet_Icc
    (g := fun _ => ENNReal.ofReal (√3 / 18 * (Y/A - 999/1000)) * ENNReal.ofReal π)
    (fun B hB => by simp [W,hB]) (fun B hB => angles hA hB)) ?_
  have hp := hA.1
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul' pi_pos.le,
    ← ENNReal.ofReal_mul' (by linarith : 0 ≤ 1001*A/1000 - -A/1000)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp; ring))

end Arch

lemma Arch.triangle {Y c k : ℝ} (hy : 0 < Y) (hc : 0 ≤ c) (hk : 0 < k) :
    (∫⁻ A in Ioc (0:ℝ) (Y/k), ENNReal.ofReal (c*(Y-k*A))) = ENNReal.ofReal (c*Y^2/(2*k)) := by
  have hi : IntegrableOn (fun A => c*(Y-k*A)) (Ioc 0 (Y/k)) :=
    (show Continuous (fun A : ℝ => c*(Y-k*A)) by fun_prop).integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (Y/k))] fun A => c*(Y-k*A) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with A hA
    exact mul_nonneg hc (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hk).mp hA.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← intervalIntegral.integral_of_le (div_nonneg hy.le hk.le),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => k*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  congr 1
  field_simp
  ring

theorem body_volume {X : ℝ} (hx : 0 < X) :
    volume (body X) ≤ ENNReal.ofReal (153 / 1000 * X) := by
  refine le_trans (Arch.volume_to_W hx) ?_
  refine le_trans (Arch.restrict_le (s := Ioc 0 (√X / (999/1000))) measurableSet_Ioc
    (g := fun A => ENNReal.ofReal ((501/500 * π * √3 / 18) * (√X - 999/1000*A)))
    (fun A hA => by simp [Arch.W, hA]) (fun A hA => Arch.interval_B hA)) ?_
  rw [Arch.triangle (sqrt_pos.mpr hx) (by positivity) (by norm_num), sq_sqrt hx.le,
    mul_div_right_comm]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ hx.le
  have hs : √(3:ℝ) ≤ 1733/1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  grw [pi_lt_d2, hs]
  norm_num

end Cb

/-! ## Stability under shifts inside a grid cell -/

namespace Cb
namespace Bulk

lemma hessian (a b c d : ℝ) :
    4*(b^2-3*a*c)*(c^2-3*b*d) - (b*c-9*a*d)^2 = 3*disc a b c d := by
  unfold disc
  ring

/- Away from small leading coefficients, all four coefficients are controlled
by the first Hessian coefficient and the discriminant bound. -/
set_option maxHeartbeats 1000000 in
lemma bounds {a b c d t U T : ℝ} (ht : 1 ≤ t) (hu : 0 < U) (hT : T = U*t)
    (hr : red a b c d) (hp : 0 < disc a b c d) (hd : disc a b c d ≤ T^4)
    (hua : U ≤ a) :
    U^2 ≤ b^2-3*a*c ∧ |a| ≤ 3*t^2*T ∧ |b| ≤ 3*t^2*T ∧
    |c| ≤ 3*t^2*T ∧ |d| ≤ 3*t^2*T := by
  have ht0 : 0 < t := by linarith
  have hT0 : 0 < T := hT.symm ▸ mul_pos hu ht0
  have he := hessian a b c d
  have hid : (2*b*(b^2-3*a*c)-3*a*(b*c-9*a*d))^2 + 27*a^2*disc a b c d =
      4*(b^2-3*a*c)^3 := by unfold disc; ring
  obtain ⟨ha,hB,hBA,hAC⟩ := hr
  set A := b^2-3*a*c with hA
  set B := b*c-9*a*d with hB'
  have hAp : 0 < A := by
    have h := hB.trans hBA
    rcases h.eq_or_lt with h | h
    · rw [← h] at he
      nlinarith only [he, hp, sq_nonneg B]
    · exact h
  have hAD : A^2 ≤ disc a b c d := by
    linarith only [he, pow_le_pow_left₀ hB hBA 2, mul_le_mul_of_nonneg_left hAC hAp.le]
  have haA : a^2 ≤ A := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hAp)
    linarith only [hid, sq_nonneg (2*b*A-3*a*B), mul_le_mul_of_nonneg_left hAD
      (sq_nonneg a), pow_pos hAp 3]
  have hAT : A ≤ T^2 := le_of_sq_le_sq (by linarith only [hAD,hd]) (sq_nonneg T)
  have haT : a ≤ T := le_of_sq_le_sq (haA.trans hAT) hT0.le
  have hb : |b| ≤ 3*T := by
    have hv : |2*b*A-3*a*B| ≤ 2*T*A := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      linarith only [hid, mul_le_mul_of_nonneg_right hAT (sq_nonneg A),
        mul_nonneg (sq_nonneg a) hp.le]
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_right _ hAp <;>
      linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2, mul_nonneg ha.le hB,
        mul_le_mul haT hBA hB hT0.le, mul_pos hT0 hAp]
  have hc : |c| ≤ 3*t*T := by
    apply le_of_mul_le_mul_left _ ha
    rw [show a * |c| = |a*c| by rw [abs_mul,abs_of_pos ha]]
    have hz : T^2 ≤ a*(t*T) := calc
      T^2 = U*(t*T) := by rw [hT]; ring
      _ ≤ a*(t*T) := mul_le_mul_of_nonneg_right hua (by positivity)
    have hb2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
    apply abs_le.mpr
    constructor <;> linarith only [hz, hA, hAp, hAT, hb2, sq_nonneg b, sq_nonneg T]
  have hd' : |d| ≤ 2*t^2*T := by
    apply le_of_mul_le_mul_left _ ha
    rw [show a * |d| = |a*d| by rw [abs_mul,abs_of_pos ha]]
    have hz : t*T^2 ≤ a*(t^2*T) := calc
      t*T^2 = U*(t^2*T) := by rw [hT]; ring
      _ ≤ a*(t^2*T) := mul_le_mul_of_nonneg_right hua (by positivity)
    have hbc : |b*c| ≤ 3*T*(3*t*T) := by
      rw [abs_mul]
      exact mul_le_mul hb hc (abs_nonneg _) (by positivity)
    apply abs_le.mpr
    constructor <;> linarith only [hz, hB', hB, hBA, hAT, (abs_le.mp hbc).1,
      (abs_le.mp hbc).2, le_mul_of_one_le_left (sq_nonneg T) ht, sq_nonneg T]
  have h1 : 3*T ≤ 3*t*T := by linarith only [le_mul_of_one_le_left hT0.le ht]
  have h2 : 3*t*T ≤ 3*t^2*T := by
    linarith only [le_mul_of_one_le_left (mul_pos ht0 hT0).le ht]
  rw [abs_of_pos ha]
  exact ⟨(pow_le_pow_left₀ hu.le hua 2).trans haA, by linarith only [haT,hT0,h1,h2],
    hb.trans (h1.trans h2), hc.trans h2, by linarith only [hd',mul_pos (sq_pos_of_pos ht0) hT0]⟩

lemma prod_close {a b x y M e : ℝ} (he : 0 ≤ e) (hem : e ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) :
    |x*y-a*b| ≤ 3*e*M := by
  have hM := he.trans hem
  have hy' : |y| ≤ 2*M := by
    have h := abs_add_le (y-b) b
    rw [sub_add_cancel] at h
    linarith
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hx hy' (abs_nonneg _) he,
    mul_le_mul ha hy (abs_nonneg _) hM]

/- Simultaneous stability of the signs and the discriminant inequalities.
The error in each Hessian coefficient is measured relative to A. -/
set_option maxHeartbeats 600000 in
lemma hessian_close {A B C A' B' C' S S' : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ A) (hAC : A ≤ C)
    (hs : 4*A*C-B^2 = 3*S) (hs' : 4*A'*C'-B'^2 = 3*S')
    (ea : |A'-A| ≤ A/10000) (eb : |B'-B| ≤ A/10000) (ec : |C'-C| ≤ A/10000) :
    0 < A' ∧ -A' ≤ 1000*B' ∧ 1000*B' ≤ 1001*A' ∧
      999*A'^2 ≤ 1000*S' ∧ S' ≤ 1001/1000*S := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp ea
  obtain ⟨b₁,b₂⟩ := abs_le.mp eb
  obtain ⟨c₁,c₂⟩ := abs_le.mp ec
  have hp : 0 < A' := by linarith
  have hc : 0 < C' := by linarith
  have hlow := mul_le_mul (show 9999*A ≤ 10000*A' by linarith)
    (show 9999*A ≤ 10000*C' by linarith) (by positivity) (by positivity)
  have hupp := mul_le_mul (show 10000*A' ≤ 10001*A by linarith)
    (show 10000*C' ≤ 10001*C by linarith) (by positivity) (by positivity)
  have hae : (10000*A')^2 ≤ (10001*A)^2 := sq_le_sq' (by linarith) (by linarith)
  have hbe : (10000*B')^2 ≤ (10001*A)^2 := sq_le_sq' (by linarith) (by linarith)
  refine ⟨hp, by linarith, by linarith, ?_, ?_⟩
  · linarith only [hs',hlow,hae,hbe,sq_nonneg A]
  · linarith only [hs, hs', hupp, pow_le_pow_left₀ hB hBA 2, sq_nonneg (B'-B),
      mul_le_mul_of_nonneg_right b₁ hB, mul_le_mul_of_nonneg_left hBA hA.le,
      mul_le_mul_of_nonneg_left hAC hA.le, sq_nonneg A]

set_option maxHeartbeats 800000 in
lemma stable {a b c d t U T w x y z e : ℝ} (ht : 1 ≤ t) (hu : 0 < U) (hT : T = U*t)
    (hr : red a b c d) (hp : 0 < disc a b c d) (hd : disc a b c d ≤ T^4)
    (hua : U ≤ a) (he : 0 ≤ e) (heu : e < U)
    (hsize : 100000*(3*e*(3*t^2*T)) ≤ U^2)
    (hw : |w-a| ≤ e) (hx : |x-b| ≤ e) (hy : |y-c| ≤ e) (hz : |z-d| ≤ e) :
    (w,x,y,z) ∈ body (1001/1000*T^4) := by
  obtain ⟨hA,ha,hb,hc,hm⟩ := bounds ht hu hT hr hp hd hua
  obtain ⟨_,hB,hBA,hAC⟩ := hr
  have hem := heu.le.trans (hua.trans ((le_abs_self _).trans ha))
  have m {i j u v : ℝ} (hi : |i| ≤ 3*t^2*T) (hj : |j| ≤ 3*t^2*T)
      (hu' : |u-i| ≤ e) (hv : |v-j| ≤ e) :=
    abs_le.mp (prod_close he hem hi hj hu' hv)
  have ea : |x^2-3*w*y-(b^2-3*a*c)| ≤ (b^2-3*a*c)/10000 := by
    obtain ⟨p,q⟩ := m hb hb hx hx
    obtain ⟨r,s⟩ := m ha hc hw hy
    apply abs_le.mpr
    constructor <;> linarith only [p,q,r,s,hsize,hA]
  have eb : |x*y-9*w*z-(b*c-9*a*d)| ≤ (b^2-3*a*c)/10000 := by
    obtain ⟨p,q⟩ := m hb hc hx hy
    obtain ⟨r,s⟩ := m ha hm hw hz
    apply abs_le.mpr
    constructor <;> linarith only [p,q,r,s,hsize,hA]
  have ec : |y^2-3*x*z-(c^2-3*b*d)| ≤ (b^2-3*a*c)/10000 := by
    obtain ⟨p,q⟩ := m hc hc hy hy
    obtain ⟨r,s⟩ := m hb hm hx hz
    apply abs_le.mpr
    constructor <;> linarith only [p,q,r,s,hsize,hA]
  obtain ⟨p,q,r,s,u⟩ := hessian_close ((sq_pos_of_pos hu).trans_le hA) hB hBA hAC
    (hessian a b c d) (hessian w x y z) ea eb ec
  have hw0 : 0 < w := by linarith only [(abs_le.mp hw).1, hua, heu]
  exact ⟨hw0,p,q,r,s,u.trans (mul_le_mul_of_nonneg_left hd (by norm_num))⟩

end Bulk

set_option maxHeartbeats 600000 in
theorem bulk_stable : ∀ᶠ t : ℕ in Filter.atTop, ∀ a b c d : ℤ, red a b c d →
    0 < disc a b c d → disc a b c d ≤ (t:ℤ)^4000 → (t:ℤ)^999 < a →
    ∀ w x y z : ℝ, |w-a| ≤ 432*(t:ℝ)^984 → |x-b| ≤ 432*(t:ℝ)^984 →
      |y-c| ≤ 432*(t:ℝ)^984 → |z-d| ≤ 432*(t:ℝ)^984 →
      (w,x,y,z) ∈ body (1001/1000 * (t:ℝ)^4000) := by
  filter_upwards [Filter.eventually_ge_atTop 400000000] with t ht
  intro a b c d hr hp hd hua w x y z hw hx hy hz
  have ht' : 400000000 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1 : 1 ≤ (t:ℝ) := by linarith
  have ht0 : 0 < (t:ℝ) := by linarith
  have hsmall : 432*(t:ℝ)^984 < (t:ℝ)^999 := calc
    _ < (t:ℝ)*(t:ℝ)^984 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = (t:ℝ)^985 := by ring
    _ ≤ (t:ℝ)^999 := pow_le_pow_right₀ h1 (by decide)
  have hsize : 100000*(3*(432*(t:ℝ)^984)*(3*(t:ℝ)^2*(t:ℝ)^1000)) ≤ ((t:ℝ)^999)^2 := calc
    _ = 388800000*(t:ℝ)^1986 := by ring
    _ ≤ (t:ℝ)*(t:ℝ)^1986 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (t:ℝ)^1987 := by ring
    _ ≤ (t:ℝ)^1998 := pow_le_pow_right₀ h1 (by decide)
    _ = ((t:ℝ)^999)^2 := by ring
  rw [show (t:ℝ)^4000 = ((t:ℝ)^1000)^4 by ring]
  refine Bulk.stable h1 (by positivity) (pow_succ (t:ℝ) 999) ?_ ?_ ?_ ?_
    (by positivity) hsmall hsize hw hx hy hz
  · unfold red at hr ⊢
    exact_mod_cast hr
  · unfold disc at hp ⊢
    exact_mod_cast hp
  · rw [← pow_mul]
    have h : ((disc a b c d : ℤ) : ℝ) ≤ (((t:ℤ)^4000 : ℤ) : ℝ) := Int.cast_le.mpr hd
    unfold disc at h ⊢
    push_cast at h
    exact h
  · exact_mod_cast hua.le

end Cb

/-! ## The cusp with small leading coefficient -/

namespace Cb.Cusp

lemma hess {a b c d : ℝ} (h : red a b c d) (hp : 0 < disc a b c d) :
    0 < b^2 - 3*a*c ∧ (b^2 - 3*a*c)^2 ≤ disc a b c d := by
  obtain ⟨_,hl,hu,hc⟩ := h
  have hA := hl.trans hu
  have e : 4*(b^2 - 3*a*c)*(c^2 - 3*b*d) = (b*c - 9*a*d)^2 + 3*disc a b c d := by
    unfold disc
    ring
  constructor
  · refine lt_of_le_of_ne hA fun he => ?_
    rw [← he] at e
    linarith only [e, hp, sq_nonneg (b*c - 9*a*d)]
  · linarith only [e, pow_le_pow_left₀ hl hu 2, mul_le_mul_of_nonneg_left hc hA]

lemma square_id (a b c d : ℝ) :
    (2*b*(b^2 - 3*a*c) - 3*a*(b*c - 9*a*d))^2 + 27*a^2*disc a b c d =
      4*(b^2 - 3*a*c)^3 := by unfold disc; ring

lemma b_bound {a b c d r : ℝ} (h : red a b c d) (hp : 0 < disc a b c d)
    (ha : a ≤ r) (hh : b^2 - 3*a*c ≤ r^2) : |b| ≤ 3*r := by
  have hA := (hess h hp).1
  have e := square_id a b c d
  obtain ⟨ha',hl,hu,_⟩ := h
  have hr := ha'.trans_le ha
  set A := b^2 - 3*a*c
  set B := b*c - 9*a*d
  have hq : |2*b*A - 3*a*B| ≤ 2*r*A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [e, mul_le_mul_of_nonneg_right hh (sq_nonneg A),
      mul_nonneg (sq_nonneg a) hp.le]
  rw [abs_le] at hq ⊢
  constructor <;> apply le_of_mul_le_mul_right _ hA
  · linarith only [hq.1, mul_pos hr hA, mul_nonneg ha'.le hl]
  · linarith only [hq.2, mul_pos hr hA, mul_le_mul ha hu hl hr.le]

lemma c_small {a b c d r v : ℝ} (h : red a b c d) (hb : |b| ≤ 3*r)
    (hh : b^2 - 3*a*c ≤ r^2) (e : a*v = r^2) : |c| ≤ 6*v := by
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ h.1 <;>
    linarith only [hb2, hh, e, sq_nonneg r, sq_nonneg b, h.2.1.trans h.2.2.1]

lemma c_large {a b c d T : ℝ} (h : red a b c d) (hp : 0 < disc a b c d)
    (hd : disc a b c d ≤ T^4) (ha : a ≤ T) (hb : |b| ≤ 3*T)
    (hh : a*T^3 ≤ (b^2 - 3*a*c)^2) : |c| ≤ 6*T := by
  have hA := (hess h hp).1
  have e : 4*(b^2 - 3*a*c)^2*c =
      4*b*(b^2 - 3*a*c)*(b*c - 9*a*d) - 3*a*(b*c - 9*a*d)^2 - 9*a*disc a b c d := by
    unfold disc
    ring
  obtain ⟨ha',hl,hu,_⟩ := h
  have hT := ha'.trans_le ha
  set A := b^2 - 3*a*c
  set B := b*c - 9*a*d
  have hD : a*disc a b c d ≤ T*A^2 := by
    linarith only [mul_le_mul_of_nonneg_left hd ha'.le, mul_le_mul_of_nonneg_left hh hT.le]
  have hB := mul_le_mul ha (pow_le_pow_left₀ hl hu 2) (sq_nonneg B) hT.le
  have hAB := mul_le_mul_of_nonneg_left hu (show 0 ≤ T*A by positivity)
  rw [abs_le] at hb ⊢
  constructor <;> apply le_of_mul_le_mul_left _ (sq_pos_of_pos hA)
  · linarith only [e, hD, hB, hAB, mul_le_mul_of_nonneg_right hb.1 (mul_nonneg hA.le hl)]
  · linarith only [e, hAB, mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hA.le hl),
      mul_nonneg ha'.le (sq_nonneg B), mul_nonneg ha'.le hp.le, mul_nonneg hT.le (sq_nonneg A)]

lemma d_small {a b c d e w : ℝ} (hd : red a b c d) (he : red a b c e)
    (hh : b^2 - 3*a*c ≤ a*w) : |d - e| ≤ w := by
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd.1 <;>
    linarith only [hd.2.1, hd.2.2.1, he.2.1, he.2.2.1, hh]

/- For fixed a,b,c the discriminant is quadratic in d. The Hessian restriction
keeps the two substituted linear factors on the same side of zero. -/
set_option maxHeartbeats 500000 in
lemma d_large {a b c d e T r w : ℝ} (hd : red a b c d) (he : red a b c e)
    (hp : 0 < disc a b c d) (hp' : 0 < disc a b c e)
    (hu : disc a b c d ≤ T^4) (hu' : disc a b c e ≤ T^4)
    (hr : 0 < r) (hh : r^2 ≤ b^2 - 3*a*c) (hs : 3*a*T^2 ≤ r^3)
    (hw : w*r^3 = T^4) : |d - e| ≤ w := by
  have hA : b^2 - 3*a*c ≤ T^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← pow_mul]
    exact (hess hd hp).2.trans hu
  have ha := hd.1
  have hq := square_id a b c d
  have hlo := hd.2.1
  have hlo' := he.2.1
  have hhi := hd.2.2.1.trans hA
  have hhi' := he.2.2.1.trans hA
  set A := b^2 - 3*a*c
  set Q := 2*b*A - 3*a*(b*c - 9*a*d)
  let Q' := 2*b*A - 3*a*(b*c - 9*a*e)
  have hbig : r^3 ≤ |Q| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [hq, pow_le_pow_left₀ (sq_nonneg r) hh 3,
      pow_le_pow_left₀ (by positivity) hs 2, mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have hdiff : |Q - Q'| ≤ r^3 := by
    apply le_trans _ hs
    rw [abs_le]
    dsimp [Q,Q']
    constructor <;> linarith only [mul_nonneg ha.le hlo, mul_nonneg ha.le hlo',
      mul_le_mul_of_nonneg_left hhi ha.le, mul_le_mul_of_nonneg_left hhi' ha.le]
  have hsum : r^3 ≤ |Q + Q'| := by
    have hab := abs_add_le (Q + Q') (Q - Q')
    rw [show Q + Q' + (Q - Q') = 2*Q by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hab
    linarith only [hab, hbig, hdiff]
  have eq : (d-e)*(Q + Q') = disc a b c e - disc a b c d := by
    dsimp [Q,Q',A,disc]
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  calc
    _ ≤ |d-e| * |Q + Q'| := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |disc a b c e - disc a b c d| := by rw [← abs_mul, eq]
    _ ≤ w*r^3 := by rw [hw, abs_le]; constructor <;> linarith only [hp,hp',hu,hu']

end Cb.Cusp

namespace Cb.Cusp

open Finset

lemma slice {α : Type} (s : Finset α) (f : α → ℤ) {w M : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ M)
    (h : ∀ x ∈ s, ∀ y ∈ s, |(f x : ℝ) - f y| ≤ w)
    (hf : ∀ z : ℤ, ((s.filter (fun x => f x = z)).card : ℝ) ≤ M) :
    (s.card : ℝ) ≤ (w+1)*M := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x,hx,hmin⟩ := s.exists_min_image f hs
  obtain ⟨y,hy,hmax⟩ := s.exists_max_image f hs
  have hsub : s.image f ⊆ Icc (f x) (f y) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨hmin i hi, hmax i hi⟩
  have hsize : ((Icc (f x) (f y)).card : ℝ) = (f y : ℝ) + 1 - f x := by
    exact_mod_cast Int.card_Icc_of_le (f x) (f y) (by linarith [hmin y hy])
  have hc : ((s.image f).card : ℝ) ≤ w+1 := by
    have hi : ((s.image f).card : ℝ) ≤ (Icc (f x) (f y)).card := by exact_mod_cast card_le_card hsub
    linarith only [hi,hsize,(abs_le.mp (h y hy x hx)).2]
  rw [card_eq_sum_card_image f s, Nat.cast_sum]
  calc
    _ ≤ ∑ _z ∈ s.image f, M := sum_le_sum fun z _ => hf z
    _ = ((s.image f).card : ℝ)*M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hm

set_option maxHeartbeats 550000 in
lemma box_card (s : Finset (ℤ × ℤ × ℤ × ℤ)) {a : ℤ} {r v w : ℝ}
    (hr : 1 ≤ r) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (h : ∀ x ∈ s, x.1 = a ∧ |(x.2.1 : ℝ)| ≤ 3*r ∧ |(x.2.2.1 : ℝ)| ≤ 6*v)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 →
      |(x.2.2.2 : ℝ) - y.2.2.2| ≤ w) :
    (s.card : ℝ) ≤ 182*r*v*w := by
  calc
    _ ≤ (6*r+1)*((12*v+1)*((w+1)*1)) := by
      refine slice s (fun x => x.2.1) (by positivity) (by positivity) ?_ ?_
      · intro x hx y hy
        apply (abs_sub _ _).trans
        linarith only [(h x hx).2.1,(h y hy).2.1]
      intro b
      refine slice _ (fun x => x.2.2.1) (by positivity) (by positivity) ?_ ?_
      · intro x hx y hy
        apply (abs_sub _ _).trans
        linarith only [(h x (mem_filter.mp hx).1).2.2,(h y (mem_filter.mp hy).1).2.2]
      intro c
      refine slice _ (fun x => x.2.2.2) (by positivity) (by positivity) ?_ ?_
      · intro x hx y hy
        simp only [mem_filter] at hx hy
        exact hd x hx.1.1 y hy.1.1 (hx.1.2.trans hy.1.2.symm) (hx.2.trans hy.2.symm)
      intro d
      rw [Nat.cast_le_one]
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_filter] at hx hy
      exact Prod.ext ((h x hx.1.1.1).1.trans (h y hy.1.1.1).1.symm)
        (Prod.ext (hx.1.1.2.trans hy.1.1.2.symm)
          (Prod.ext (hx.1.2.trans hy.1.2.symm) (hx.2.trans hy.2.symm)))
    _ ≤ (7*r)*((13*v)*((2*w)*1)) := by gcongr <;> linarith
    _ = 182*r*v*w := by ring

end Cb.Cusp

namespace Cb.Cusp

open Finset

/- Write T = a U⁴ and split at A = (a U³)². In each case the three
scale parameters have product a³ U¹⁵.
The d interval may depend on b and c. -/
set_option maxHeartbeats 700000 in
lemma fixed_lead (s : Finset (ℤ × ℤ × ℤ × ℤ)) {a : ℤ} {T U : ℝ}
    (ha : 1 ≤ (a : ℝ)) (hu : 3 ≤ U) (ht : T = (a : ℝ)*U^4)
    (h : ∀ x ∈ s, x.1 = a ∧ red (a : ℝ) x.2.1 x.2.2.1 x.2.2.2 ∧
      0 < disc (a : ℝ) x.2.1 x.2.2.1 x.2.2.2 ∧ disc (a : ℝ) x.2.1 x.2.2.1 x.2.2.2 ≤ T^4) :
    (s.card : ℝ)*a*U ≤ 364*T^4 := by
  let r := (a : ℝ)*U^3
  let v := (a : ℝ)*U^6
  let w := (a : ℝ)*U^7
  have hu1 : 1 ≤ U := by linarith
  have hap : 0 < (a : ℝ) := by linarith
  have har : (a : ℝ) ≤ r := le_mul_of_one_le_right hap.le (one_le_pow₀ hu1)
  have hat : (a : ℝ) ≤ T := by rw [ht]; exact le_mul_of_one_le_right hap.le (one_le_pow₀ hu1)
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hu1)
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hu1)
  have er : (a : ℝ)*v = r^2 := by dsimp [r,v]; ring
  have es : (a : ℝ)*T^3 = (r^2)^2 := by rw [ht]; dsimp [r]; ring
  have ew : w*r^3 = T^4 := by rw [ht]; dsimp [w,r]; ring
  have hsep : 3*(a : ℝ)*T^2 ≤ r^3 := by
    rw [ht]
    dsimp [r]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (a : ℝ)^3*U^8 by positivity)]
  let p := fun x : ℤ × ℤ × ℤ × ℤ => (x.2.1 : ℝ)^2 - 3*(a : ℝ)*(x.2.2.1 : ℝ) ≤ r^2
  have hs : ((s.filter p).card : ℝ) ≤ 182*r*v*v := by
    refine box_card _ (a := a) (ha.trans har) hv hv ?_ ?_
    · intro x hx
      obtain ⟨hx,hA⟩ := mem_filter.mp hx
      obtain ⟨he,hr,hp,_⟩ := h x hx
      have hb := b_bound hr hp har hA
      exact ⟨he,hb,c_small hr hb hA er⟩
    intro x hx y hy hbx hcx
    obtain ⟨hx,hA⟩ := mem_filter.mp hx
    have hr' := (h y (mem_filter.mp hy).1).2.1
    rw [← hbx, ← hcx] at hr'
    exact d_small (h x hx).2.1 hr' (by rw [er]; exact hA)
  have hl : ((s.filter (fun x => ¬ p x)).card : ℝ) ≤ 182*T*T*w := by
    refine box_card _ (a := a) (ha.trans hat) (ha.trans hat) hw ?_ ?_
    · intro x hx
      obtain ⟨hx,hA⟩ := mem_filter.mp hx
      obtain ⟨he,hr,hp,hd⟩ := h x hx
      have hb := b_bound hr hp hat (le_of_sq_le_sq
        (by rw [← pow_mul]; exact (hess hr hp).2.trans hd) (sq_nonneg T))
      refine ⟨he,hb,c_large hr hp hd hat hb ?_⟩
      rw [es]
      exact pow_le_pow_left₀ (sq_nonneg r) (le_of_not_ge hA) 2
    intro x hx y hy hbx hcx
    obtain ⟨hx,hA⟩ := mem_filter.mp hx
    obtain ⟨_,hr,hp,hd⟩ := h x hx
    obtain ⟨_,hr',hp',hd'⟩ := h y (mem_filter.mp hy).1
    rw [← hbx, ← hcx] at hr' hp' hd'
    exact d_large hr hr' hp hp' hd hd' (hap.trans_le har) (le_of_not_ge hA) hsep ew
  calc
    _ ≤ (182*r*v*v + 182*T*T*w)*a*U := by
      rw [← card_filter_add_card_filter_not (s := s) p, Nat.cast_add]
      gcongr
    _ = 364*T^4 := by rw [ht]; dsimp [r,v,w]; ring

end Cb.Cusp

namespace Cb
open Filter Finset

namespace Cusp

lemma grow : ∀ᶠ t : ℕ in atTop, 1 ≤ Real.log t ∧
    (364000 * (Real.log t)^3)^4 ≤ (t : ℝ) := by
  have hb := (Real.isLittleO_pow_log_id_atTop (n := 12)).bound
    (show 0 < 1 / (364000:ℝ)^4 by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hb, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (1:ℝ))] with t h hl
  change 1 ≤ Real.log t at hl
  change ‖(Real.log t)^12‖ ≤ 1/(364000:ℝ)^4 * ‖(t:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_div, inv_mul_eq_div] at h
  refine ⟨hl, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

lemma root_factor {a T V : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hV : V^4*a ≤ T) :
    ∃ U : ℝ, V ≤ U ∧ T = a * U^4 := by
  let U := Real.sqrt (Real.sqrt (T/a))
  have he : U^4 = T/a := by
    dsimp [U]
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  refine ⟨U, le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.sqrt_nonneg _) ?_, ?_⟩
  · rw [he]
    exact (le_div_iff₀ ha).mpr hV
  · rw [he, mul_div_cancel₀ _ ha.ne']

end Cusp

set_option maxHeartbeats 1000000 in
theorem cusp_count : ∀ᶠ t : ℕ in atTop, ∀ S : Finset (ℤ × ℤ × ℤ × ℤ),
    (∀ x ∈ S, red x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ 0 < D x ∧ D x ≤ (t:ℤ)^4000 ∧
      x.1 ≤ (t:ℤ)^999) → (S.card:ℝ) ≤ (t:ℝ)^4000 / (Real.log t)^2 := by
  filter_upwards [Cusp.grow] with t ht
  obtain ⟨hl,hg⟩ := ht
  let T := (t : ℝ)^1000
  let V := 364000*(Real.log t)^3
  have hT0 : 0 ≤ T := pow_nonneg (Nat.cast_nonneg _) _
  have he : (t:ℝ)^4000 = T^4 := by dsimp [T]; rw [← pow_mul]
  have hv : 3 ≤ V := by
    dsimp [V]
    linarith only [one_le_pow₀ hl (n := 3)]
  have hvp : 0 < V := by linarith
  intro S hS
  let f := fun x : ℤ × ℤ × ℤ × ℤ => x.1.toNat
  have hm : Set.MapsTo f S (Icc 1 (t^999) : Finset ℕ) := by
    intro x hx
    have ha := (hS x hx).1.1
    have hu := (hS x hx).2.2.2
    rw [← Nat.cast_pow] at hu
    apply mem_Icc.mpr
    dsimp [f]
    omega
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, he]
  calc
    _ ≤ ∑ i ∈ Icc 1 (t^999), (364*T^4/V)*(i : ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
      have ha : 1 ≤ (i : ℝ) := by exact_mod_cast hi
      have hap : 0 < (i : ℝ) := by linarith
      have hvT : V^4*i ≤ T := by
        calc
          _ ≤ (t:ℝ)*((t:ℝ)^999) :=
            mul_le_mul hg (by exact_mod_cast hi') (by positivity) (by positivity)
          _ = T := by dsimp [T]; rw [← pow_succ']
      obtain ⟨U,hu,ht⟩ := Cusp.root_factor hap hT0 hvT
      have hfix : ((S.filter (fun x => f x = i)).card : ℝ)*i*U ≤ 364*T^4 := by
        have hf := Cusp.fixed_lead (S.filter (fun x => f x = i)) (a := (i : ℤ)) (T := T)
          (by simpa only [Int.cast_natCast] using ha) (hv.trans hu)
          (by simpa only [Int.cast_natCast] using ht)
        rw [Int.cast_natCast] at hf
        apply hf
        intro x hx
        obtain ⟨hx,hxi⟩ := mem_filter.mp hx
        obtain ⟨hr,hp,hd,_⟩ := hS x hx
        have ha' := hr.1
        dsimp [f] at hxi
        have hxa : x.1 = (i : ℤ) := by omega
        refine ⟨hxa, ?_⟩
        rw [← he]
        unfold D at hp hd
        rw [hxa] at hr hp hd
        unfold red at hr ⊢
        unfold disc at hp hd ⊢
        exact_mod_cast And.intro hr (And.intro hp hd)
      rw [← div_eq_mul_inv, le_div_iff₀ hap, le_div_iff₀ hvp]
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hfix
    _ = (364*T^4/V)*(harmonic (t^999) : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ (364*T^4/V)*(1000 * Real.log t) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (by norm_num)
        (pow_nonneg hT0 _)) hvp.le)
      apply (harmonic_le_one_add_log _).trans
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
      linarith only [hl]
    _ = T^4 / (Real.log t)^2 := by
      have hlp : 0 < Real.log t := by linarith
      dsimp [V]
      field_simp
      ring

end Cb

/-! ## Counting occupied cells by volume -/

namespace Cb
open MeasureTheory

/- Every occupied cell contributes its whole volume to the thickening, and
at most B lattice points to S. Integer division also handles negative coordinates. -/
set_option maxHeartbeats 800000 in
theorem grid_count (S : Finset (ℤ × ℤ × ℤ × ℤ)) (L : ℕ) (hl : 0 < L) (V B : ℝ)
    (hv : 0 ≤ V) (hb : 0 ≤ B) (A : Set (ℝ × ℝ × ℝ × ℝ)) (hm : volume A ≤ ENNReal.ofReal V)
    (hthick : ∀ x ∈ S, ∀ w y z r : ℝ, |w-x.1| ≤ L → |y-x.2.1| ≤ L →
      |z-x.2.2.1| ≤ L → |r-x.2.2.2| ≤ L → (w,y,z,r) ∈ A)
    (hbox : ∀ u : ℤ × ℤ × ℤ × ℤ, ((S ∩ cube u L).card : ℝ) ≤ B) :
    (S.card : ℝ) * (L:ℝ)^4 ≤ V * B := by
  have hL : 0 < (L : ℤ) := by exact_mod_cast hl
  let key (x : ℤ × ℤ × ℤ × ℤ) := (x.1 / L, x.2.1 / L, x.2.2.1 / L, x.2.2.2 / L)
  let T := S.image key
  have hc : (S.card : ℝ) ≤ T.card * B := by
    calc
      _ = ∑ i ∈ T, ((S.filter (fun x => key x = i)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image key S, Nat.cast_sum]
      _ ≤ ∑ _i ∈ T, B := by
        refine Finset.sum_le_sum fun i _ => le_trans ?_ (hbox
          (i.1 * L, i.2.1 * L, i.2.2.1 * L, i.2.2.2 * L))
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hs,rfl⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_inter.mpr ⟨hs, ?_⟩
        simp only [key, cube, Finset.mem_product, Finset.mem_Ico]
        have h (a : ℤ) := (Int.ediv_eq_iff_of_pos hL).mp (rfl : a / L = a / L)
        exact ⟨h _, h _, h _, h _⟩
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  let J (i : ℤ) := Set.Ico ((i:ℝ)*L) (i* (L:ℝ) + L)
  let cell (i : ℤ × ℤ × ℤ × ℤ) := J i.1 ×ˢ J i.2.1 ×ˢ J i.2.2.1 ×ˢ J i.2.2.2
  have hu {a b : ℤ} {x : ℝ} (ha : x ∈ J a) (hb' : x ∈ J b) : a = b := by
    have h {i j : ℤ} (hi : x ∈ J i) (hj : x ∈ J j) : i ≤ j := by
      by_contra! hlt
      have hji : (j:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
      have hm' := mul_le_mul_of_nonneg_right hji (Nat.cast_nonneg (α := ℝ) L)
      linarith only [hm', hi.1, hj.2]
    exact le_antisymm (h ha hb') (h hb' ha)
  have hd : Set.PairwiseDisjoint (↑T) cell := by
    intro i _ j _ hne
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact hne (Prod.ext (hu h1.1 h2.1) (Prod.ext (hu h1.2.1 h2.2.1)
      (Prod.ext (hu h1.2.2.1 h2.2.2.1) (hu h1.2.2.2 h2.2.2.2))))
  have hmeas (i) (_ : i ∈ T) : MeasurableSet (cell i) :=
    measurableSet_Ico.prod (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hcell (i) : volume (cell i) = (L : ENNReal)^4 := by
    simp only [cell, J, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      add_sub_cancel_left, ENNReal.ofReal_natCast]
    ring
  have hsub : (⋃ i ∈ T, cell i) ⊆ A := by
    have hdif (a : ℤ) (w : ℝ) (hw : w ∈ J (a/L)) : |w-a| ≤ L := by
      have h : (a:ℝ) ∈ J (a/L) := by
        simp only [J, Set.mem_Ico]
        exact_mod_cast (Int.ediv_eq_iff_of_pos hL).mp (rfl : a / L = a / L)
      exact abs_le.mpr ⟨by linarith only [h.2, hw.1], by linarith only [h.1, hw.2]⟩
    refine Set.iUnion₂_subset fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    intro y hy
    exact hthick x hx _ _ _ _ (hdif _ _ hy.1) (hdif _ _ hy.2.1)
      (hdif _ _ hy.2.2.1) (hdif _ _ hy.2.2.2)
  have hvb : (T.card : ℝ) * (L : ℝ)^4 ≤ V := by
    apply (ENNReal.ofReal_le_ofReal_iff hv).mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h := (measure_mono hsub).trans hm
    rwa [measure_biUnion_finset hd hmeas, Finset.sum_congr rfl (fun i _ => hcell i),
      Finset.sum_const, nsmul_eq_mul] at h
  calc
    _ ≤ (T.card * B) * (L : ℝ)^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = T.card * (L : ℝ)^4 * B := by ring
    _ ≤ V * B := mul_le_mul_of_nonneg_right hvb hb

end Cb

/-! ## The fixed congruence modulo 432 -/

namespace Cb
open Finset

namespace LocalCount

-- The residue counts in Left to Solve parent note 599240.
-- Modulo 16, a square that is a multiple of four only needs its base modulo four.
set_option maxHeartbeats 2000000 in
theorem count16 :
    ((univ : Finset (ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)).filter
      (fun x => D x = 12)).card = 6144 := by
  let π := ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4)
  let g := fun x : ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16 =>
    (π x.1, π x.2.1, π x.2.2.1, π x.2.2.2)
  let good := fun a b c d : ZMod 4 =>
    let u := b*c + a*d
    let v := a^2*d^2 - a*c^3 - b^3*d
    (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 2)
  let G := fun x : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 =>
    good x.1 x.2.1 x.2.2.1 x.2.2.2
  have step : ∀ u v : ZMod 16, u^2 + 4*v = 12 ↔
      (π u = 0 ∧ π v = 3) ∨ (π u = 2 ∧ π v = 2) := by decide +kernel
  have test (a b c d : ZMod 16) :
      disc a b c d = 12 ↔ good (π a) (π b) (π c) (π d) := by
    have hid : disc a b c d = (b*c+a*d)^2 + 4*(a^2*d^2-a*c^3-b^3*d) := by
      unfold disc
      have h16 : (16 : ZMod 16) = 0 := by decide
      linear_combination (a*b*c*d-2*a^2*d^2) * h16
    rw [hid, step]
    simp only [map_add, map_mul, map_sub, map_pow, good]
  have fiber : ∀ a : ZMod 4, (univ.filter (fun x : ZMod 16 => π x = a)).card = 4 := by
    decide +kernel
  have fibers (y : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :
      (univ.filter (fun x => g x = y)).card = 256 := by
    let s := fun t : ZMod 4 => univ.filter (fun x : ZMod 16 => π x = t)
    rw [show univ.filter (fun x => g x = y) = s y.1 ×ˢ s y.2.1 ×ˢ s y.2.2.1 ×ˢ s y.2.2.2 by
      ext x
      simp [g, s, Prod.ext_iff]]
    simp only [card_product, s, fiber]
  let _ : DecidablePred G := fun x => by unfold G good; infer_instance
  have H : (univ.filter G).card = 24 := by decide +kernel
  rw [card_filter, ← sum_fiberwise univ g]
  calc
    _ = ∑ y, if G y then 256 else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [← fibers y]
      have he : ∀ x ∈ univ.filter (fun x => g x = y), D x = 12 ↔ G y := by
        intro x hx
        rw [← (mem_filter.mp hx).2]
        exact test _ _ _ _
      rw [sum_congr rfl (g := fun _ => if G y then 1 else 0)
        (fun x hx => if_congr (he x hx) rfl rfl)]
      simp [sum_const]
    _ = 6144 := by rw [← sum_filter, sum_const, H]; decide

-- Modulo 27 the discriminant is affine in the last coordinate. Its slope
-- is invertible unless the second coefficient is a multiple of three.
theorem affine27 (a b c : ZMod 27) (hb : b^3 ≠ 0) :
    (∑ d : ZMod 27, if disc a b c d = 24 then 1 else 0) = 1 := by
  let r := -4*b^3
  let s := 18*a*b*c
  have hr : IsUnit r := by
    have h : ∀ t : ZMod 27, t^3 ≠ 0 → (-4*t^3)^18 = 1 := by decide +kernel
    exact IsUnit.of_mul_eq_one (r^17) (by rw [← pow_succ']; exact h b hb)
  have hs : s^2 = 0 := by
    simp only [s, mul_pow, show (18 : ZMod 27)^2 = 0 by decide, zero_mul]
  have hu : IsUnit (r+s) := by
    apply isUnit_of_mul_isUnit_left (y := r-s)
    rw [← sq_sub_sq, hs, sub_zero]
    exact hr.pow 2
  obtain ⟨i, hi⟩ := isUnit_iff_exists_inv.mp hu
  have H (d : ZMod 27) :
      disc a b c d = 24 ↔ d = i*(24-(b^2*c^2-4*a*c^3)) := by
    rw [← hu.mul_right_inj (b := d), ← mul_assoc, hi, one_mul, eq_sub_iff_add_eq]
    simp only [disc, r, s, show (27 : ZMod 27) = 0 by decide]
    ring_nf
  simp_rw [H]
  simp

theorem pair27 (b c : ZMod 27) :
    (∑ a : ZMod 27, ∑ d : ZMod 27, if disc a b c d = 24 then 1 else 0) =
      if b^3 = 0 ∧ c^3 = 0 then 0 else 27 := by
  by_cases hb : b^3 = 0
  · by_cases hc : c^3 = 0
    · have h : ∀ u v : ZMod 27, u^3 = 0 → v^3 = 0 → u^2*v^2 = 0 ∧ 18*u = 0 := by
        decide +kernel
      obtain ⟨hbc, h18⟩ := h b c hb hc
      have hz (a d : ZMod 27) : disc a b c d = 0 := by
        unfold disc
        rw [hbc, hb, hc, show (27 : ZMod 27) = 0 by decide, mul_right_comm 18 a b, h18]
        ring
      simp [hb, hc, hz, show (0 : ZMod 27) ≠ 24 by decide]
    · have h (a d : ZMod 27) : disc a b c d = disc d c b a := by unfold disc; ring
      rw [sum_comm]
      simp_rw [h, fun d => affine27 d c b hc]
      simp [hc, ZMod.card]
  · simp_rw [fun a => affine27 a b c hb]
    simp [hb, ZMod.card]

theorem count27 :
    ((univ : Finset (ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27)).filter
      (fun x => D x = 24)).card = 17496 := by
  rw [card_filter]
  simp only [Fintype.sum_prod_type, D]
  rw [sum_comm]
  calc
    _ = ∑ b : ZMod 27, ∑ c : ZMod 27, if b^3 = 0 ∧ c^3 = 0 then 0 else 27 := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => pair27 b c
    _ = 17496 := by decide +kernel

end LocalCount

theorem local_card :
    ((univ : Finset (ZMod 432 × ZMod 432 × ZMod 432 × ZMod 432)).filter
      (fun x => D x = 348)).card * 324 = 432^4 := by
  let e := ZMod.chineseRemainder (by decide : Nat.Coprime 16 27)
  let e₂ := (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
  let e₃ := (e.toEquiv.prodCongr e₂).trans (Equiv.prodProdProdComm _ _ _ _)
  let e₄ := (e.toEquiv.prodCongr e₃).trans (Equiv.prodProdProdComm _ _ _ _)
  let A := (univ : Finset (ZMod 16 × ZMod 16 × ZMod 16 × ZMod 16)).filter (fun x => D x = 12)
  let B := (univ : Finset (ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27)).filter (fun x => D x = 24)
  have h : ((univ : Finset (ZMod 432 × ZMod 432 × ZMod 432 × ZMod 432)).filter
      (fun x => D x = 348)).card = (A ×ˢ B).card := by
    apply card_equiv e₄
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_product, A, B]
    rw [← e.injective.eq_iff, show e (348 : ZMod 432) = (12,24) by rw [map_ofNat]; decide]
    simp only [D, disc, map_sub, map_add, map_mul, map_pow, map_ofNat, Prod.ext_iff]
    rfl
  rw [h, card_product, show A.card = 6144 from LocalCount.count16,
    show B.card = 17496 from LocalCount.count27]
  decide

end Cb

namespace Cb
open Finset
namespace LocalTransfer

theorem unit_criterion (M : ℕ) (x : ℤ) :
    M.Coprime x.natAbs ↔ IsUnit (x : ZMod M) := by
  rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime]
  have cast_eq {b : ℤ} (h : x = b) : (x : ZMod M) = b := congrArg _ h
  rcases Int.natAbs_eq x with h | h
  · rw [cast_eq h, Int.cast_natCast]
  · rw [cast_eq h, Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]

-- Within one residue class, division by 432 followed by a translation maps
-- the original interval injectively into an interval of length L.
theorem coord_mem {u x k : ℤ} {s : ZMod 432} {L : ℕ}
    (hs : (x : ZMod 432) = s) (hx : x ∈ Ico u (u + ((432*L : ℕ) : ℤ))) :
    x / 432 + k * (x % 432) ∈
      Ico ((u - (s.val : ℤ) + 431) / 432 + k * s.val)
        ((u - (s.val : ℤ) + 431) / 432 + k * s.val + L) := by
  rw [← hs, ZMod.val_intCast]
  simp only [mem_Ico, Nat.cast_mul, Nat.cast_ofNat] at hx ⊢
  omega

theorem coord_inj {x y k : ℤ} (hs : (x : ZMod 432) = y)
    (h : x / 432 + k * (x % 432) = y / 432 + k * (y % 432)) : x = y := by
  have hm : x % 432 = y % 432 := (ZMod.intCast_eq_intCast_iff' x y 432).mp hs
  rw [hm] at h
  omega

theorem coord_cast {M : ℕ} {k : ℤ} (hk : (432 : ZMod M) * k = 1) (x : ℤ) :
    (x : ZMod M) = 432 * ((x / 432 + k * (x % 432) : ℤ) : ZMod M) := by
  rw [Int.cast_add, Int.cast_mul, mul_add, ← mul_assoc, hk, one_mul, add_comm]
  have he := congrArg (fun n : ℤ => (n : ZMod M)) (Int.emod_add_mul_ediv x 432).symm
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using he

theorem transfer_coprime {M : ℕ} {k : ℤ} (hk : (432 : ZMod M) * k = 1)
    (x : ℤ × ℤ × ℤ × ℤ) (hx : M.Coprime (D x).natAbs) :
    let f := fun z : ℤ => z / 432 + k * (z % 432)
    M.Coprime (disc (f x.1) (f x.2.1) (f x.2.2.1) (f x.2.2.2)).natAbs := by
  intro f
  have ht : ((D x : ℤ) : ZMod M) = 432^4 *
      ((disc (f x.1) (f x.2.1) (f x.2.2.1) (f x.2.2.2) : ℤ) : ZMod M) := by
    simp only [D, disc, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [coord_cast hk x.1, coord_cast hk x.2.1, coord_cast hk x.2.2.1, coord_cast hk x.2.2.2]
    unfold f
    ring
  rw [unit_criterion, ht] at hx
  exact (unit_criterion _ _).mpr (isUnit_of_mul_isUnit_right hx)

end LocalTransfer

open LocalTransfer in
theorem local_transfer (M L : ℕ) (hc : M.Coprime 6) (B : ℝ)
    (h : ∀ u : ℤ × ℤ × ℤ × ℤ,
      (((cube u L).filter (fun x => Nat.Coprime M (D x).natAbs)).card : ℝ) ≤ B)
    (u : ℤ × ℤ × ℤ × ℤ) :
    (((cube u (432*L)).filter
      (fun x => D x % 432 = 348 ∧ Nat.Coprime M (D x).natAbs)).card : ℝ) ≤
      (432:ℝ)^4 / 324 * B := by
  have hc' : M.Coprime 432 := (hc.pow_right 4).of_dvd_right (by decide)
  obtain ⟨k, l, hkl⟩ := hc'.symm.isCoprime
  have hk : (432 : ZMod M) * k = 1 := by
    have hcast := congrArg (fun n : ℤ => (n : ZMod M)) hkl
    simpa [mul_comm] using hcast
  let S := (cube u (432*L)).filter (fun x => D x % 432 = 348 ∧ M.Coprime (D x).natAbs)
  let T := (univ : Finset (ZMod 432 × ZMod 432 × ZMod 432 × ZMod 432)).filter
    (fun x => D x = 348)
  let r : ℤ × ℤ × ℤ × ℤ → ZMod 432 × ZMod 432 × ZMod 432 × ZMod 432 :=
    fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)
  have hs : Set.MapsTo r S T := by
    intro x hx
    simp only [mem_coe, T, mem_filter, mem_univ, true_and]
    have ht := (ZMod.intCast_eq_intCast_iff' (D x) 348 432).mpr (mem_filter.mp hx).2.1
    simpa only [r, D, disc, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat] using ht
  have scale (n : ℕ) (hn : n * 324 = 432^4) : (n : ℝ) = 432^4 / 324 := by
    apply (eq_div_iff (by norm_num : (324:ℝ) ≠ 0)).mpr
    exact_mod_cast hn
  have ht := scale T.card local_card
  change (S.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hs, Nat.cast_sum]
  calc
    _ ≤ ∑ _s ∈ T, B := by
      refine sum_le_sum fun s _ => ?_
      let v := fun (j : ℤ) (t : ZMod 432) => (j - (t.val : ℤ) + 431) / 432 + k * t.val
      let w := (v u.1 s.1, v u.2.1 s.2.1, v u.2.2.1 s.2.2.1, v u.2.2.2 s.2.2.2)
      refine le_trans ?_ (h w)
      rw [Nat.cast_le]
      let f := fun x : ℤ => x / 432 + k * (x % 432)
      apply card_le_card_of_injOn (fun x => (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2))
      · intro x hx
        obtain ⟨hx, hxs⟩ := mem_filter.mp hx
        obtain ⟨hx, _, hcop⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨?_, transfer_coprime hk x hcop⟩
        simp only [cube, mem_product] at hx ⊢
        simp only [r, Prod.ext_iff] at hxs
        exact ⟨coord_mem hxs.1 hx.1, coord_mem hxs.2.1 hx.2.1,
          coord_mem hxs.2.2.1 hx.2.2.1, coord_mem hxs.2.2.2 hx.2.2.2⟩
      · intro x hx y hy hxy
        have hr := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        simp only [r, Prod.ext_iff] at hr hxy ⊢
        exact ⟨coord_inj hr.1 hxy.1, coord_inj hr.2.1 hxy.2.1,
          coord_inj hr.2.2.1 hxy.2.2.1, coord_inj hr.2.2.2 hxy.2.2.2⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, ht]

end Cb

/-! ## A finite upper bound sieve -/

namespace Cb
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace SelAux

-- Interval inversion adapted to real sums. Copyright (c) 2023 Arend Mellendijk.
-- Released under Apache 2.0 licence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L32-L69 (via LTS Wiki)
lemma interval {Q l m : ℕ} (hQ : Squarefree Q) (hm : m ∣ Q) :
    (∑ d ∈ Q.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
    if l = m then (μ l : ℝ) else 0 := by
  have h : ∀ n > 0, n ∈ {i : ℕ | Squarefree i} →
      (∑ d ∈ n.divisors, if l ∣ d then (μ d : ℝ) else 0) =
      if l = n then (μ l : ℝ) else 0 := by
    apply (sum_eq_iff_sum_mul_moebius_eq_on _ (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
    intro n hn hsq
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * if l = b then (μ l : ℝ) else 0)]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_divisors, hn.ne', ne_eq, not_false_eq_true,
      and_true]
    split_ifs with hl
    · have hn' := Nat.div_mul_cancel hl
      have hcop : (n/l).Coprime l := Nat.coprime_of_squarefree_mul (by rw [hn']; exact hsq)
      rw [← Int.cast_mul, ← isMultiplicative_moebius.map_mul_of_coprime hcop, hn']
    · rfl
  have hs := hQ.squarefree_of_dvd hm
  rw [← h m (Nat.pos_of_ne_zero hs.ne_zero) hs, ← sum_filter, ← sum_filter,
    ← Nat.divisors_filter_dvd_of_dvd hQ.ne_zero hm, filter_filter]
  simp only [and_comm]

-- The pairs k | d | m inject into the truncated divisor set by (k,m) ↦ m/k.
lemma cap (s : BoundingSieve) (R : ℕ) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ * (∑ m ∈ s.prodPrimes.divisors with m ≤ R,
      if d ∣ m then s.selbergTerms m else 0) ≤
    ∑ m ∈ s.prodPrimes.divisors with m ≤ R, s.selbergTerms m := by
  let T := s.prodPrimes.divisors.filter (· ≤ R)
  let I := d.divisors ×ˢ T.filter (d ∣ ·)
  let f := fun x : ℕ × ℕ => x.2 / x.1
  have aux (x : ℕ × ℕ) (hx : x ∈ I) :
      f x ∈ T ∧ d.lcm (f x) = x.2 ∧ x.2 / f x = x.1 ∧
      (s.selbergTerms x.1)⁻¹ * s.selbergTerms x.2 = s.selbergTerms (f x) := by
    obtain ⟨hk, hm⟩ := mem_product.mp hx
    obtain ⟨ht, hdm⟩ := mem_filter.mp hm
    obtain ⟨hmp, hmr⟩ := mem_filter.mp ht
    have hkd := dvd_of_mem_divisors hk
    have hkm := hkd.trans hdm
    have hfm : f x ∣ x.2 := Nat.div_dvd_of_dvd hkm
    have hmul : f x * x.1 = x.2 := Nat.div_mul_cancel hkm
    have hs := squarefree_of_mem_divisors_prodPrimes hmp
    have hc : (f x).Coprime x.1 := Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hs)
    refine ⟨mem_filter.mpr ⟨mem_divisors.mpr ⟨hfm.trans (dvd_of_mem_divisors hmp),
      prodPrimes_ne_zero⟩, (Nat.div_le_self _ _).trans hmr⟩,
      Nat.dvd_antisymm (Nat.lcm_dvd hdm hfm) ?_, Nat.div_div_self hkm hs.ne_zero, ?_⟩
    · conv_lhs => rw [← hmul]
      exact hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right _ _) (hkd.trans (Nat.dvd_lcm_left _ _))
    · rw [selbergTerms_isMultiplicative.map_div_of_coprime hkm hc
        (selbergTerms_pos (hkd.trans hd)).ne', div_eq_mul_inv, mul_comm]
  have hinj : Set.InjOn f I := by
    intro x hx y hy he
    obtain ⟨_, h₁, h₂, _⟩ := aux x hx
    obtain ⟨_, h₃, h₄, _⟩ := aux y hy
    have hm : x.2 = y.2 := h₁.symm.trans ((congrArg (Nat.lcm d) he).trans h₃)
    exact Prod.ext (by rw [← h₂, ← h₄, hm, he]) hm
  rw [nu_inv_eq_sum_divisors_inv_selbergTerms hd, ← sum_filter,
    Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hd, ← sum_filter,
    sum_mul_sum, ← sum_product']
  calc
    _ = ∑ n ∈ I.image f, s.selbergTerms n := by
      rw [sum_image hinj]
      exact sum_congr rfl fun x hx => (aux x hx).2.2.2
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        exact (aux x hx).1
      · exact fun m hm _ => (selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hm).1)).le

lemma error (s : BoundingSieve) (R : ℕ) (w : ℕ → ℝ)
    (h₁ : ∀ d, d ∣ s.prodPrimes → |w d| ≤ 1) (h₂ : ∀ d, R < d → w d = 0) :
    s.errSum (lambdaSquared w) ≤
      ∑ d ∈ s.prodPrimes.divisors with d ≤ R^2, ((d.divisors.card : ℝ)^2) * |s.rem d| := by
  rw [errSum, sum_filter]
  refine sum_le_sum fun d hd => ?_
  by_cases hr : d ≤ R^2
  · rw [if_pos hr, lambdaSquared]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ ∑ i ∈ d.divisors, ∑ j ∈ d.divisors, (1:ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
        split_ifs
        · rw [abs_mul]
          exact mul_le_one₀ (h₁ _ ((dvd_of_mem_divisors hi).trans (dvd_of_mem_divisors hd)))
            (abs_nonneg _) (h₁ _ ((dvd_of_mem_divisors hj).trans (dvd_of_mem_divisors hd)))
        · simp
      _ = _ := by simp [sq]
  · have hz : lambdaSquared w d = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      split_ifs with he
      · by_cases hi' : R < i
        · rw [h₂ i hi', zero_mul]
        by_cases hj' : R < j
        · rw [h₂ j hj', mul_zero]
        exact (hr (by rw [he, sq]; exact (Nat.lcm_le_mul (pos_of_mem_divisors hi)
          (pos_of_mem_divisors hj)).trans (Nat.mul_le_mul (le_of_not_gt hi') (le_of_not_gt hj')))).elim
      · rfl
    simp [hz, hr]

end SelAux

set_option maxHeartbeats 800000 in
theorem selberg_bound (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    s.siftedSum ≤ s.totalMass / (∑ d ∈ s.prodPrimes.divisors with d ≤ R, s.selbergTerms d) +
      ∑ d ∈ s.prodPrimes.divisors with d ≤ R^2, ((d.divisors.card : ℝ)^2) * |s.rem d| := by
  let T := s.prodPrimes.divisors.filter (· ≤ R)
  let G := ∑ m ∈ T, s.selbergTerms m
  let A := fun d : ℕ => ∑ m ∈ T, if d ∣ m then s.selbergTerms m else 0
  let w := fun d : ℕ => (s.nu d)⁻¹ * ((μ d : ℝ) * A d) / G
  have hT (m : ℕ) (hm : m ∈ T) : m ∣ s.prodPrimes :=
    dvd_of_mem_divisors (mem_filter.mp hm).1
  have hG : 0 < G := sum_pos (fun m hm => selbergTerms_pos (hT m hm))
    ⟨1, mem_filter.mpr ⟨mem_divisors.mpr ⟨one_dvd _, prodPrimes_ne_zero⟩, hR⟩⟩
  have h₀ : w 1 = 1 := by
    have ha : A 1 = G := by simp [A, G]
    simp [w, ha, s.nu_mult.map_one, hG.ne']
  have h₁ (d : ℕ) (hd : d ∣ s.prodPrimes) : |w d| ≤ 1 := by
    have ha : 0 ≤ A d := by
      refine sum_nonneg fun m hm => ?_
      split_ifs
      · exact (selbergTerms_pos (hT m hm)).le
      · exact le_rfl
    have hμ : |(μ d : ℝ)| = 1 := by
      exact_mod_cast abs_moebius_eq_one_of_squarefree (squarefree_of_dvd_prodPrimes hd)
    dsimp only [w]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (nu_pos_of_dvd_prodPrimes hd)),
      hμ, one_mul, abs_of_nonneg ha, abs_of_pos hG, div_le_iff₀ hG, one_mul]
    exact SelAux.cap s R hd
  have h₂ (d : ℕ) (hd : R < d) : w d = 0 := by
    have ha : A d = 0 := by
      refine sum_eq_zero fun m hm => if_neg (fun hdm => ?_)
      exact hd.not_ge ((Nat.le_of_dvd (pos_of_mem_divisors (mem_filter.mp hm).1) hdm).trans
        (mem_filter.mp hm).2)
    simp [w, ha]
  have ht (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
      (if l ≤ R then (μ l : ℝ) * s.selbergTerms l else 0) / G := by
    rw [← sum_filter]
    calc
      _ = (∑ d ∈ s.prodPrimes.divisors with l ∣ d, (μ d : ℝ) * A d) / G := by
        rw [sum_div]
        refine sum_congr rfl fun d hd => ?_
        dsimp only [w]
        rw [← mul_div_assoc, ← mul_assoc,
          mul_inv_cancel₀ (nu_ne_zero (dvd_of_mem_divisors (mem_filter.mp hd).1)), one_mul]
      _ = (∑ m ∈ T, if l = m then (μ l : ℝ) * s.selbergTerms m else 0) / G := by
        simp only [A, mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        refine congrArg (· / G) (sum_congr rfl fun m hm => ?_)
        rw [sum_filter]
        simp only [← ite_and]
        simpa only [sum_mul, ite_mul, zero_mul] using congrArg (· * s.selbergTerms m)
          (SelAux.interval (l := l) s.prodPrimes_squarefree (hT m hm))
      _ = _ := by rw [sum_ite_eq]; simp [T, hl]
  have hm : s.mainSum (lambdaSquared w) = G⁻¹ := by
    rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    calc
      _ = ∑ l ∈ s.prodPrimes.divisors, if l ≤ R then s.selbergTerms l / G^2 else 0 := by
        refine sum_congr rfl fun l hl => ?_
        rw [ht l hl]
        split_ifs
        · have hμ : (μ l : ℝ)^2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_of_mem_divisors_prodPrimes hl)
          have hg := selbergTerms_pos (dvd_of_mem_divisors hl)
          rw [div_pow, mul_pow, hμ, one_mul]
          field_simp
        · simp
      _ = G⁻¹ := by
        rw [← sum_filter, ← sum_div]
        change G / G^2 = G⁻¹
        field_simp
  have hf := siftedSum_le_mainSum_errSum_of_upperMoebius (s := s) _
    (upperMoebius_lambdaSquared w h₀)
  rw [hm, ← div_eq_mul_inv] at hf
  exact hf.trans (add_le_add le_rfl (SelAux.error s R w h₁ h₂))

end Cb

/-! ## A harmonic lower bound for the sieve denominator -/

namespace Cb
open Finset

namespace Denom

private lemma bump_nonneg {p : ℕ} (h : p.Prime) :
    0 ≤ (p : ℝ) / (p^2 - 1 : ℝ) := by
  have h' : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
  exact div_nonneg (by positivity) (by nlinarith)

private lemma selberg_factor {s : BoundingSieve} {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hnu : s.nu = rho) :
    (∏ p ∈ d.primeFactors, (1 + (p : ℝ) / (p^2 - 1 : ℝ))) * ((d : ℝ)⁻¹ *
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = s.selbergTerms d := by
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
    rw [prod_inv_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (BoundingSieve.squarefree_of_dvd_prodPrimes hd)]
  rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu hd,
    ← hprod, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have h₁ : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
  have h₂ : 0 < (p : ℝ)^2 - 1 := by nlinarith
  have h₃ : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)
  have h₄ : 0 < 1 - s.nu p :=
    sub_pos.mpr (s.nu_lt_one_of_prime p h ((Nat.dvd_of_mem_primeFactors hp).trans hd))
  have h₅ : s.nu p = ((p : ℝ)^2 + p - 1) / (p : ℝ)^3 := by
    rw [hnu, rho, ArithmeticFunction.prodPrimeFactors_apply h.ne_zero, h.primeFactors,
      prod_singleton]
  have h₀ : 0 < (p : ℝ) := by linarith
  simp only [← div_eq_mul_inv]
  rw [← mul_div_assoc, div_eq_div_iff h₃.ne' h₄.ne', h₅]
  field_simp
  ring

/-- For fixed d = gcd(n, P), the prime factors of n/d are among those of d, plus 2 and 3. -/
private lemma fibre {s : BoundingSieve} {d R : ℕ} (hd : d ∣ s.prodPrimes)
    (hp : s.prodPrimes = P R) :
    (∑ n ∈ Icc 1 R with n.gcd s.prodPrimes = d, (n : ℝ)⁻¹) ≤
      3 * ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by
  classical
  let F := (Icc 1 R).filter fun n => n.gcd s.prodPrimes = d
  let A := insert 2 (insert 3 d.primeFactors)
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hd
  have hdvd (n : ↥F) : d ∣ n.val := by
    rw [← (mem_filter.mp n.property).2]
    exact Nat.gcd_dvd_left _ _
  have fact (n : ↥F) : n.val / d ∈ Nat.factoredNumbers A := by
    apply Nat.mem_factoredNumbers'.mpr
    intro p hpd h
    have hpn := h.trans (Nat.div_dvd_of_dvd (hdvd n))
    have hR := mem_Icc.mp (mem_filter.mp n.property).1
    have hle := (Nat.le_of_dvd hR.1 hpn).trans hR.2
    simp only [A, mem_insert, Nat.mem_primeFactors_of_ne_zero hd0]
    by_cases h5 : 5 ≤ p
    · refine Or.inr (Or.inr ⟨hpd, ?_⟩)
      rw [← (mem_filter.mp n.property).2]
      apply Nat.dvd_gcd hpn
      rw [hp, P]
      exact dvd_prod_of_mem (fun q => q) (mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, hle⟩, hpd⟩)
    have := hpd.eq_two_or_odd
    have := hpd.two_le
    omega
  let j (n : ↥F) : ↥(Nat.factoredNumbers A) := ⟨n.val / d, fact n⟩
  have hj : Function.Injective j := by
    intro n m h
    have e : n.val / d = m.val / d := congrArg Subtype.val h
    apply Subtype.ext
    exact (Nat.div_mul_cancel (hdvd n)).symm.trans ((congrArg (· * d) e).trans
      (Nat.div_mul_cancel (hdvd m)))
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, by simp [mul_comm]⟩
  have hsmall : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p h
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hsmall A).2.mul_left ((d : ℝ)⁻¹)
  have hsum := sum_le_hasSum (F.attach.image j) (fun n _ => show 0 ≤ (d : ℝ)⁻¹ *
    (n.val : ℝ)⁻¹ by positivity) hs
  rw [sum_image hj.injOn] at hsum
  have hlarge (p : ℕ) (h : p ∈ d.primeFactors) : 5 ≤ p := by
    have hpp := Nat.prime_of_mem_primeFactors h
    have hm : p ∈ s.prodPrimes.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, (Nat.dvd_of_mem_primeFactors h).trans hd,
        BoundingSieve.prodPrimes_ne_zero⟩
    rw [hp, P, Nat.primeFactors_prod (fun _ hq => (mem_filter.mp hq).2)] at hm
    exact (mem_Icc.mp (mem_filter.mp hm).1).1
  have h₂ : 2 ∉ d.primeFactors := fun h => absurd (hlarge 2 h) (by decide)
  have h₃ : 3 ∉ d.primeFactors := fun h => absurd (hlarge 3 h) (by decide)
  have hA : A.filter Nat.Prime = A := by
    refine filter_eq_self.mpr fun p h => ?_
    simp only [A, mem_insert] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · exact Nat.prime_of_mem_primeFactors h
  calc
    _ = ∑ n ∈ F.attach, (d : ℝ)⁻¹ * f (j n).val := by
      rw [← sum_attach F (fun n => (n : ℝ)⁻¹)]
      refine sum_congr rfl fun n _ => ?_
      change (n.val : ℝ)⁻¹ = (d : ℝ)⁻¹ * ((n.val / d : ℕ) : ℝ)⁻¹
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd n)]
    _ ≤ _ := hsum
    _ = _ := by
      rw [hA, show A = insert 2 (insert 3 d.primeFactors) from rfl,
        prod_insert (by simp [h₂]), prod_insert h₃]
      change (d : ℝ)⁻¹ * ((1 - ((2 : ℕ) : ℝ)⁻¹)⁻¹ * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ *
        ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)) = _
      norm_num
      ring

lemma weighted (s : BoundingSieve) (R : ℕ) (hp : s.prodPrimes = P R) (hnu : s.nu = rho)
    (w : ℕ → ℝ) (hw : ∀ d, d ∣ s.prodPrimes → 0 ≤ w d ∧
      w d ≤ ∏ p ∈ d.primeFactors, (1 + (p : ℝ) / (p^2 - 1 : ℝ))) :
    (∑ n ∈ Icc 1 R, w (n.gcd s.prodPrimes) * (n : ℝ)⁻¹) ≤
      3 * ∑ d ∈ s.prodPrimes.divisors with d ≤ R, s.selbergTerms d := by
  have hm : ∀ n ∈ Icc 1 R, n.gcd s.prodPrimes ∈ s.prodPrimes.divisors.filter (· ≤ R) := by
    intro n h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,
      BoundingSieve.prodPrimes_ne_zero⟩, (Nat.gcd_le_left _ (mem_Icc.mp h).1).trans (mem_Icc.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun n => n.gcd s.prodPrimes) hm, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hf := fibre hd' hp
  calc
    _ = w d * ∑ n ∈ Icc 1 R with n.gcd s.prodPrimes = d, (n : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun n h => by rw [(mem_filter.mp h).2]
    _ ≤ _ := mul_le_mul (hw d hd').2 hf (sum_nonneg fun _ _ => by positivity)
      ((hw d hd').1.trans (hw d hd').2)
    _ = _ := by rw [mul_left_comm, selberg_factor hd' hnu]

end Denom

theorem denom_bound (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R)
    (hp : s.prodPrimes = P R) (hnu : s.nu = rho) :
    Real.log R / 3 ≤ ∑ d ∈ s.prodPrimes.divisors with d ≤ R, s.selbergTerms d := by
  have hh := Denom.weighted s R hp hnu (fun _ => 1) fun d _ => ⟨zero_le_one,
    one_le_prod (fun p h => le_add_of_nonneg_right
      (Denom.bump_nonneg (Nat.prime_of_mem_primeFactors h)))⟩
  simp only [one_mul] at hh
  have hl := log_add_one_le_harmonic R
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hl
  simp only [Rat.cast_inv, Rat.cast_natCast] at hl
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm]
  exact (Real.log_le_log (by exact_mod_cast (show 0 < R from hR)) (by norm_num)).trans (hl.trans hh)

end Cb

namespace Cb
open Finset

theorem P_squarefree (R : ℕ) : Squarefree (P R) := by
  unfold P
  refine squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hne => ?_)
    fun _ hp => (mem_filter.mp hp).2.squarefree
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne)

theorem P_prime_bound {p R : ℕ} (hp : p.Prime) (hd : p ∣ P R) : 5 ≤ p ∧ p ≤ R := by
  have h := Nat.mem_primeFactors.mpr ⟨hp, hd, (P_squarefree R).ne_zero⟩
  rw [P, Nat.primeFactors_prod (fun _ hq => (mem_filter.mp hq).2)] at h
  exact mem_Icc.mp (mem_filter.mp h).1

theorem P_coprime (R : ℕ) : (P R).Coprime 6 := by
  refine Nat.coprime_of_dvd fun p hp hd h => ?_
  have h5 := (P_prime_bound hp hd).1
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h' | h'
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h').not_gt (by omega)
  · exact (Nat.le_of_dvd (by decide : 0 < 3) h').not_gt (by omega)

theorem sieve_apply {α : Type} (S : Finset α) (f : α → ℕ) (R : ℕ) (hr : 1 < R) :
    ((S.filter (fun x => (P R).Coprime (f x))).card : ℝ) ≤ 3 * S.card / Real.log R +
      (∑ q ∈ (P R).divisors with q ≤ R^2, ((q.divisors.card : ℝ)^2) *
        |((S.filter (fun x => q ∣ f x)).card : ℝ) - rho q * S.card|) := by
  have hρ (p : ℕ) (hp : p.Prime) : 0 < rho p ∧ rho p < 1 := by
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    rw [rho, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    refine ⟨div_pos (by nlinarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
    nlinarith [mul_pos (pow_pos (sub_pos.mpr h) 2) (show 0 < (p : ℝ) + 1 by positivity)]
  let s : BoundingSieve := {
    support := S.image f
    prodPrimes := P R
    prodPrimes_squarefree := P_squarefree R
    weights := fun n => ((S.filter fun x => f x = n).card : ℝ)
    weights_nonneg := fun _ => by positivity
    totalMass := S.card
    nu := rho
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := fun p hp _ => (hρ p hp).1
    nu_lt_one_of_prime := fun p hp _ => (hρ p hp).2 }
  have hf (t : ℕ → Prop) [DecidablePred t] :
      (∑ n ∈ s.support, if t n then s.weights n else 0) =
      ((S.filter (fun x => t (f x))).card : ℝ) := by
    dsimp only [s]
    rw [← sum_filter, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    congr 2
    exact filter_congr fun x hx => by simp [mem_image_of_mem f hx]
  have h0 : s.siftedSum = ((S.filter (fun x => (P R).Coprime (f x))).card : ℝ) :=
    hf ((P R).Coprime)
  rw [← h0]
  refine (selberg_bound s R hr.le).trans (add_le_add ?_ ?_)
  · have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast hr)
    have hm : 0 ≤ s.totalMass := by change 0 ≤ (S.card : ℝ); positivity
    refine (div_le_div_of_nonneg_left hm (by positivity) (denom_bound s R hr.le rfl rfl)).trans
      (le_of_eq ?_)
    change (S.card : ℝ) / (Real.log R / 3) = 3 * S.card / Real.log R
    ring
  · refine le_of_eq (sum_congr rfl fun q _ => ?_)
    have hq : s.multSum q = ((S.filter (fun x => q ∣ f x)).card : ℝ) := hf (q ∣ ·)
    rw [BoundingSieve.rem, hq]

end Cb

/-! ## Fourier transform of the singular cubics -/

namespace Cb

def pair4 {R : Type} [CommRing R] (x y : R × R × R × R) : R :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2

def dualD {R : Type} [CommRing R] (x : R × R × R × R) : R :=
  disc x.1 (3*x.2.1) (3*x.2.2.1) x.2.2.2

def mod4 (q : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : ZMod q × ZMod q × ZMod q × ZMod q :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2)

def cont4 (x : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs (Nat.gcd x.2.2.1.natAbs x.2.2.2.natAbs))

noncomputable def spec4 (q : ℕ) [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (y : ZMod q × ZMod q × ZMod q × ZMod q) : ℂ :=
  ∑ x : ZMod q × ZMod q × ZMod q × ZMod q, if D x = 0 then ψ (pair4 x y) else 0

noncomputable def freq (H : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-(H : ℤ)) H) ×ˢ (Finset.Icc (-(H : ℤ)) H) ×ˢ
    (Finset.Icc (-(H : ℤ)) H) ×ˢ (Finset.Icc (-(H : ℤ)) H)).erase 0

end Cb

namespace Cb
namespace CubicPlane

open Finset
open scoped Classical

variable {K : Type} [Field K]

/-- The gradient of a binary cubic vanishes at this projective point. -/
def atRoot (t : Option K) (x : K × K × K × K) : Prop :=
  match t with
  | none => x.1 = 0 ∧ x.2.1 = 0
  | some r => 3*x.1*r^2 + 2*x.2.1*r + x.2.2.1 = 0 ∧
              x.2.1*r^2 + 2*x.2.2.1*r + 3*x.2.2.2 = 0

/-- Multiply a linear form by the square of the linear factor at the chosen point. -/
def plane (t : Option K) (s : K × K) : K × K × K × K :=
  match t with
  | none => (0, 0, s.1, s.2)
  | some r => (s.1, s.2 - 2*r*s.1, r^2*s.1 - 2*r*s.2, r^2*s.2)

lemma plane_injective (t : Option K) : Function.Injective (plane t) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases t <;> simp only [plane, Prod.mk.injEq, true_and] at h
  · exact Prod.ext h.1 h.2
  · obtain ⟨rfl,hb,_⟩ := h
    exact Prod.ext rfl (by simpa using hb)

lemma root_iff (h3 : (3 : K) ≠ 0) (t : Option K) (x : K × K × K × K) :
    atRoot t x ↔ ∃ s, plane t s = x := by
  constructor
  · rcases x with ⟨a,b,c,d⟩
    cases t with
    | none =>
      rintro ⟨ha,hb⟩
      exact ⟨(c,d), Prod.ext ha.symm (Prod.ext hb.symm rfl)⟩
    | some r =>
      simp only [atRoot]
      rintro ⟨hf,hg⟩
      refine ⟨(a,b + 2*r*a), ?_⟩
      simp only [plane, Prod.mk.injEq, true_and]
      refine ⟨by ring, ?_, ?_⟩
      · linear_combination -hf
      · apply mul_left_cancel₀ h3
        linear_combination 2*r*hf - hg
  · rintro ⟨⟨a,b⟩,rfl⟩
    cases t <;> simp [plane, atRoot]
    constructor <;> ring

lemma unique_root (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : K × K × K × K)
    (hx : x ≠ 0) (hd : D x = 0) : ∃! t, atRoot t x := by
  rcases x with ⟨a,b,c,d⟩
  change disc a b c d = 0 at hd
  unfold disc at hd
  let A := b^2 - 3*a*c
  let B := b*c - 9*a*d
  have lin (r : K) : b*(3*a*r^2 + 2*b*r + c) - 3*a*(b*r^2 + 2*c*r + 3*d)
      = 2*A*r + B := by dsimp [A, B]; ring
  by_cases ha : A = 0
  · have hb : B = 0 := by
      apply sq_eq_zero_iff.mp
      dsimp [A, B] at *
      linear_combination 4*(c^2-3*b*d)*ha - 3*hd
    by_cases h : a = 0
    · have h' : b = 0 := sq_eq_zero_iff.mp (by simpa [A, h] using ha)
      refine ⟨none, ⟨h, h'⟩, ?_⟩
      rintro (_|r) hr
      · rfl
      · simp [atRoot,h,h'] at hr
        obtain ⟨hc,hg⟩ := hr
        have hd' : d = 0 := by simpa [hc,h3] using hg
        exact (hx (by simp [h,h',hc,hd'])).elim
    have hn := mul_ne_zero h3 h
    have sq (r : K) : (3*a*r + b)^2 = 3*a*(3*a*r^2+2*b*r+c) := by
      dsimp [A] at ha
      linear_combination ha
    let t := -b/(3*a)
    have ht : 3*a*t = -b := mul_div_cancel₀ _ hn
    have hf : 3*a*t^2 + 2*b*t + c = 0 := by
      apply (mul_eq_zero.mp _).resolve_left hn
      rw [← sq, ht, neg_add_cancel, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨some t, ⟨hf, ?_⟩, ?_⟩
    · apply (mul_eq_zero.mp _).resolve_left hn
      simpa [hf, ha, hb] using lin t
    · rintro (_|r) hr
      · exact (h hr.1).elim
      · have hh : 3*a*r + b = 0 := sq_eq_zero_iff.mp (by rw [sq, hr.1, mul_zero])
        exact congrArg some (mul_left_cancel₀ hn ((eq_neg_of_add_eq_zero_left hh).trans ht.symm))
  · have hn := mul_ne_zero h2 ha
    let t := -B/(2*A)
    have ht : 2*A*t = -B := mul_div_cancel₀ _ hn
    refine ⟨some t, ⟨?_, ?_⟩, ?_⟩
    · change 3*a*t^2 + 2*b*t + c = 0
      apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hn)
      calc
        _ = 3*a*(2*A*t)^2 + 2*b*(2*A)*(2*A*t) + (2*A)^2*c := by ring
        _ = 0 := by rw [ht]; dsimp [A,B]; linear_combination -9*a*hd
    · change b*t^2 + 2*c*t + 3*d = 0
      apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hn)
      calc
        _ = b*(2*A*t)^2 + 2*c*(2*A)*(2*A*t) + (2*A)^2*(3*d) := by ring
        _ = 0 := by rw [ht]; dsimp [A,B]; linear_combination -3*b*hd
    · rintro (_|r) hr
      · obtain ⟨h,h'⟩ := (show a = 0 ∧ b = 0 from hr)
        exact (ha (by simp [A,h,h'])).elim
      · have hh : 2*A*r + B = 0 := by rw [← lin, hr.1, hr.2]; ring
        exact congrArg some (mul_left_cancel₀ hn ((eq_neg_of_add_eq_zero_left hh).trans ht.symm))

variable [Fintype K]

lemma multiplicity [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x : K × K × K × K) (w : ℂ) :
    (∑ t : Option K, if atRoot t x then w else 0) =
      (if D x = 0 then w else 0) + if x = 0 then (Fintype.card K : ℂ) * w else 0 := by
  by_cases hx : x = 0
  · have hz (t : Option K) : atRoot t 0 := by cases t <;> simp [atRoot]
    simp [hx, hz, D, disc, Fintype.card_option, add_mul, add_comm]
  rw [if_neg hx, add_zero]
  split_ifs with hd
  · obtain ⟨t,ht,uniq⟩ := unique_root h2 h3 x hx hd
    rw [sum_eq_single_of_mem t (mem_univ _), if_pos ht]
    exact fun r _ hrt => if_neg fun hr => hrt (uniq r hr)
  apply sum_eq_zero
  intro t _
  refine if_neg fun ht => hd ?_
  obtain ⟨⟨a,b⟩,rfl⟩ := (root_iff h3 t x).mp ht
  cases t <;> simp only [plane, D, disc] <;> ring

/-- Reversing the order and scaling the middle coefficients realises duality. -/
def flip4 (y : K × K × K × K) : K × K × K × K :=
  (y.2.2.2, -(3*y.2.2.1), 3*y.2.1, -y.1)

lemma plane_transform (h3 : (3 : K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (y : K × K × K × K) (t : Option K) :
    (∑ x : K × K × K × K, if atRoot t x then ψ (pair4 x y) else 0) =
      if atRoot t (flip4 y) then (Fintype.card K : ℂ)^2 else 0 := by
  have im : univ.filter (atRoot t) = univ.image (plane t) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, root_iff h3]
  rw [← sum_filter, im, sum_image (plane_injective t).injOn, Fintype.sum_prod_type]
  suffices ∃ A B : K, (∀ a b, pair4 (plane t (a,b)) y = a*A + b*B) ∧
      (atRoot t (flip4 y) ↔ A = 0 ∧ B = 0) by
    obtain ⟨A,B,h,h'⟩ := this
    simp_rw [h, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, AddChar.sum_mulShift _ hψ, h']
    split_ifs <;> simp_all [sq]
  rcases y with ⟨u,v,w,z⟩
  cases t with
  | none =>
    exact ⟨w, z, by intros; simp [plane, pair4], by simp [atRoot, flip4, h3, and_comm]⟩
  | some r =>
    refine ⟨u-2*r*v+r^2*w, v-2*r*w+r^2*z, ?_, ?_⟩
    · intros; simp only [pair4,plane]; ring
    · simp only [atRoot,flip4]
      have e : 3*z*r^2 + 2 * (-(3*w))*r + 3*v = 3*(v-2*r*w+r^2*z) := by ring
      have f : -(3*w)*r^2 + 2*(3*v)*r + 3*(-u) = -(3*(u-2*r*v+r^2*w)) := by ring
      rw [e,f]
      simp [h3, and_comm]

end CubicPlane

open CubicPlane Finset

/-- The unnormalised local transform of singular binary cubics.
Compare Taniguchi and Thorne, arXiv:1707.01850, (27). -/
theorem prime_spec {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) (y : ZMod p × ZMod p × ZMod p × ZMod p) :
    spec4 p ψ y = if y = 0 then (p:ℂ)^3 + p^2 - p
                  else if dualD y = 0 then (p:ℂ)^2 - p else -(p:ℂ) := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : D (flip4 y) = dualD y := by unfold D flip4 dualD disc; dsimp; ring
  have hz : flip4 y = 0 ↔ y = 0 := by
    rcases y with ⟨u,v,w,z⟩
    change (z,-(3*w),3*v,-u) = ((0,0,0,0) : ZMod p × ZMod p × ZMod p × ZMod p) ↔
      (u,v,w,z) = (0,0,0,0)
    simp [h3, and_comm, and_assoc]
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun t _ => plane_transform h3 ψ hψ y t)
  rw [sum_comm] at h
  simp_rw [multiplicity h2 h3, sum_add_distrib, hd, hz, ZMod.card] at h
  have he : spec4 p ψ y + p =
      (if dualD y = 0 then (p:ℂ)^2 else 0) + if y = 0 then p * (p:ℂ)^2 else 0 := by
    simpa [spec4, pair4, AddChar.map_zero_eq_one] using h
  by_cases h0 : y = 0
  · have hz' : dualD y = 0 := by simp [h0, dualD, disc]
    rw [if_pos h0]
    rw [if_pos h0, if_pos hz'] at he
    linear_combination he
  rw [if_neg h0]
  rw [if_neg h0, add_zero] at he
  split_ifs at * <;> linear_combination he

end Cb

namespace Cb

/- Split the two additive characters and the four coefficient sums together. -/
set_option maxHeartbeats 1000000 in
theorem spec4_coprime {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (ψ : AddChar (ZMod (m*n)) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ (χ : AddChar (ZMod m) ℂ) (ξ : AddChar (ZMod n) ℂ),
      χ.IsPrimitive ∧ ξ.IsPrimitive ∧ ∀ y : ℤ × ℤ × ℤ × ℤ,
        spec4 (m*n) ψ (mod4 (m*n) y) = spec4 m χ (mod4 m y) * spec4 n ξ (mod4 n y) := by
  let e := ZMod.chineseRemainder hc
  let χ := ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  let ξ := ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  refine ⟨χ, ξ, ?_, ?_, ?_⟩
  · apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro a h
    have ha : e.symm (a,0) = 0 := (hψ.zmod_char_eq_one_iff _ _).mp h
    exact congrArg Prod.fst (e.symm.map_eq_zero_iff.mp ha)
  · apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro a h
    have ha : e.symm (0,a) = 0 := (hψ.zmod_char_eq_one_iff _ _).mp h
    exact congrArg Prod.snd (e.symm.map_eq_zero_iff.mp ha)
  let f := (RingHom.fst _ _).comp e.toRingHom
  let g := (RingHom.snd _ _).comp e.toRingHom
  have splitψ (t : ZMod (m*n)) : ψ t = χ (f t) * ξ (g t) := by
    change ψ t = ψ (e.symm ((e t).1, 0)) * ψ (e.symm (0, (e t).2))
    rw [← ψ.map_add_eq_mul, ← map_add]
    simp
  let E₂ := (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
  let E₃ := (e.toEquiv.prodCongr E₂).trans (Equiv.prodProdProdComm _ _ _ _)
  let E₄ := (e.toEquiv.prodCongr E₃).trans (Equiv.prodProdProdComm _ _ _ _)
  intro y
  unfold spec4
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E₄ _ _ ?_
  intro x
  have hd : D x = 0 ↔ D (E₄ x).1 = 0 ∧ D (E₄ x).2 = 0 := by
    rw [← e.map_eq_zero_iff, Prod.ext_iff]
    change f (D x) = 0 ∧ g (D x) = 0 ↔ _
    simp only [D, disc, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  have hf : f (pair4 x (mod4 (m*n) y)) = pair4 (E₄ x).1 (mod4 m y) := by
    simp only [pair4, mod4, map_add, map_mul, map_intCast]
    rfl
  have hg : g (pair4 x (mod4 (m*n) y)) = pair4 (E₄ x).2 (mod4 n y) := by
    simp only [pair4, mod4, map_add, map_mul, map_intCast]
    rfl
  rw [splitψ, hf, hg]
  simp only [hd, ite_mul, zero_mul, mul_ite, mul_zero, ite_and]
  split_ifs <;> rfl

/- The total mass and a divisibility bound for each frequency, including the trivial modulus. -/
set_option maxHeartbeats 800000 in
theorem spec4_on_squarefree (q : ℕ) :
    ∀ [NeZero q], Squarefree q → q.Coprime 6 →
      ∀ (ψ : AddChar (ZMod q) ℂ), ψ.IsPrimitive →
      spec4 q ψ 0 = (rho q : ℂ) * (q:ℂ)^4 ∧
      ∀ y : ℤ × ℤ × ℤ × ℤ,
        ‖spec4 q ψ (mod4 q y)‖ ≤ (q.divisors.card : ℝ) * q *
          (Nat.gcd q (dualD y).natAbs : ℝ) * (Nat.gcd q (cont4 y) : ℝ) := by
  induction q using Nat.recOnMul with
  | zero => intro _ hs; exact (hs.ne_zero rfl).elim
  | one =>
    intro _ _ _ ψ _
    have h (y : ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1) : spec4 1 ψ y = 1 := by
      let : Unique (ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1) :=
        ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
      unfold spec4
      rw [Fintype.sum_unique, if_pos (Subsingleton.elim _ _),
        Subsingleton.elim (pair4 _ _) (0 : ZMod 1), ψ.map_zero_eq_one]
    simp [h, rho, ArithmeticFunction.prodPrimeFactors_apply]
  | prime p hp =>
    intro _ _ hc ψ hψ
    have : Fact p.Prime := ⟨hp⟩
    have hp5 : 5 ≤ p := by
      by_contra! h
      interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hc (by decide)
    have h := prime_spec hp5 ψ hψ
    constructor
    · rw [h, if_pos rfl, rho, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
        hp.primeFactors, Finset.prod_singleton]
      have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      field_simp
    intro y
    have he : mod4 p y = 0 ↔ p ∣ cont4 y := by
      simp only [mod4, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, cont4, Nat.dvd_gcd_iff,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    have hd : dualD (mod4 p y) = 0 ↔ p ∣ (dualD y).natAbs := by
      rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [dualD, disc, mod4]
    have div2 : p.divisors.card = 2 := by simp [hp.divisors, hp.ne_one.symm]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hp2 : (p : ℝ) ≤ (p : ℝ)^2 := by nlinarith
    have hp3 : (p : ℝ)^2 ≤ (p : ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (p:ℝ)) (sub_nonneg.mpr hp1)]
    rw [h, div2]
    by_cases h₀ : mod4 p y = 0
    · have hz : dualD (mod4 p y) = 0 := by rw [h₀]; simp [dualD, disc]
      rw [if_pos h₀, Nat.gcd_eq_left (hd.mp hz), Nat.gcd_eq_left (he.mp h₀),
        show (p : ℂ)^3 + p^2 - p = (((p : ℝ)^3 + p^2 - p : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      norm_num
      nlinarith
    rw [if_neg h₀, (hp.coprime_iff_not_dvd.mpr (mt he.mpr h₀)).gcd_eq_one]
    by_cases hz : dualD (mod4 p y) = 0
    · rw [if_pos hz, Nat.gcd_eq_left (hd.mp hz),
        show (p : ℂ)^2 - p = (((p : ℝ)^2 - p : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      norm_num
      nlinarith
    rw [if_neg hz, (hp.coprime_iff_not_dvd.mpr (mt hd.mpr hz)).gcd_eq_one]
    simp
    linarith
  | mul m n ihm ihn =>
    intro _ hs hc ψ hψ
    obtain ⟨hmn, hm, hn⟩ := Nat.squarefree_mul_iff.mp hs
    have : NeZero m := ⟨hm.ne_zero⟩
    have : NeZero n := ⟨hn.ne_zero⟩
    obtain ⟨hmc, hnc⟩ := Nat.coprime_mul_iff_left.mp hc
    obtain ⟨χ, ξ, hχ, hξ, he⟩ := spec4_coprime hmn ψ hψ
    obtain ⟨hm₀, hm'⟩ := ihm hm hmc χ hχ
    obtain ⟨hn₀, hn'⟩ := ihn hn hnc ξ hξ
    constructor
    · have hz := he 0
      simp only [mod4, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, Prod.mk_zero_zero] at hz
      have hmultip : rho.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
      rw [hz, hm₀, hn₀, hmultip.map_mul_of_coprime hmn]
      push_cast
      ring
    intro y
    have hg (k : ℕ) : Nat.gcd (m*n) k = Nat.gcd m k * Nat.gcd n k := by
      rw [Nat.gcd_comm, hmn.gcd_mul k, Nat.gcd_comm k m, Nat.gcd_comm k n]
    rw [he, norm_mul, hmn.card_divisors_mul, hg, hg]
    refine (mul_le_mul (hm' y) (hn' y) (norm_nonneg _) (by positivity)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem spec4_zero {q : ℕ} [NeZero q] (hs : Squarefree q) (hc : q.Coprime 6)
    (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive) :
    spec4 q ψ 0 = (rho q : ℂ) * (q:ℂ)^4 :=
  (spec4_on_squarefree q hs hc ψ hψ).1

theorem norm_spec4_le {q : ℕ} [NeZero q] (hs : Squarefree q) (hc : q.Coprime 6)
    (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive) (y : ℤ × ℤ × ℤ × ℤ) :
    ‖spec4 q ψ (mod4 q y)‖ ≤ (q.divisors.card : ℝ) * q *
      (Nat.gcd q (dualD y).natAbs : ℝ) * (Nat.gcd q (cont4 y) : ℝ) :=
  (spec4_on_squarefree q hs hc ψ hψ).2 y

end Cb

/-! ## The elementary divisor estimate -/

namespace Cb
open Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L206-L212 (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L214-L268 (via LTS Wiki)
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

theorem small_tau_mul (k C : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ t^k → C * n.divisors.card ≤ t := by
  let e : ℝ := 1 / (2 * ((k:ℝ)+1))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨B,hB,h⟩ := divisors_card_le_rpow e he
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (((C:ℝ)*B)^2))]
    with t ht hct n hn
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hpow : (n:ℝ)^e ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ) ≤ (t:ℝ)^k by exact_mod_cast hn) he.le).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le ht'
    unfold e
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
  have hcb : (C:ℝ) * B ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hct
  have hfinal : (C:ℝ) * n.divisors.card ≤ (t:ℝ) := calc
    _ ≤ (C:ℝ) * (B * (n:ℝ)^e) := mul_le_mul_of_nonneg_left (h n) (by positivity)
    _ = ((C:ℝ) * B) * (n:ℝ)^e := (mul_assoc _ _ _).symm
    _ ≤ Real.sqrt t * Real.sqrt t := mul_le_mul hcb hpow (by positivity) (by positivity)
    _ = t := Real.mul_self_sqrt (by positivity)
  exact_mod_cast hfinal

theorem small_tau (k : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ t^k → n.divisors.card ≤ t := by
  simpa only [one_mul] using small_tau_mul k 1

end Cb

/-! ## Counting singular dual frequencies -/

namespace Cb
open Finset Filter

namespace DualZero

/- When a*c ≠ 0, the sign of the square root is determined by the cubic
covariant, so a single signed divisor of a*c recovers both b and d. -/
lemma root {a b c d : ℤ} (h : disc a (3*b) (3*c) d = 0) :
    ∃ r : ℤ, a*c = (b-r)*(b+r) ∧
      2*(b^2-a*c)*r = 2*b^3 - 3*a*b*c + a^2*d := by
  let A := b^2-a*c
  let E := 2*b^3 - 3*a*b*c + a^2*d
  have he : E^2 = (2*A)^2 * A := by
    apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
    unfold disc at h
    dsimp [A,E]
    linear_combination -a^2 * h
  by_cases hA : A = 0
  · rw [hA, mul_zero, sq_eq_zero_iff] at he
    refine ⟨0, ?_, by rw [mul_zero]; exact he.symm⟩
    dsimp [A] at hA
    linear_combination -hA
  obtain ⟨r,hr⟩ := (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    (show (2*A)^2 ∣ E^2 from ⟨A,he⟩)
  refine ⟨r, ?_, hr.symm⟩
  rw [hr,mul_pow] at he
  have hh := mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by decide) hA)) he
  dsimp [A] at hh
  linear_combination hh

lemma four_insert {α : Type} [DecidableEq α] (a b c d : α) (s : Finset α) :
    (insert a (insert b (insert c (insert d s)))).card ≤ s.card + 4 := by
  have := card_insert_le a (insert b (insert c (insert d s)))
  have := card_insert_le b (insert c (insert d s))
  have := card_insert_le c (insert d s)
  have := card_insert_le d s
  omega

set_option maxHeartbeats 1000000 in
lemma bound (I : Finset ℤ) (m : ℕ)
    (hm : ∀ a ∈ I, ∀ c ∈ I, (a*c).natAbs.divisors.card ≤ m) :
    ((I ×ˢ I ×ˢ I ×ˢ I).filter (fun x => dualD x = 0)).card ≤
      I.card * I.card * (m * 2 + 4) := by
  let g := fun (a c k : ℤ) =>
    let b := (k + a*c/k)/2
    (a,b,c,(2*(b^2-a*c)*(b-k) - 2*b^3 + 3*a*b*c)/(a^2))
  let f := fun (x : ℤ × ℤ) =>
    let i := x.1
    let j := x.2
    insert (0,0,i,j) (insert (0,i,j,3*j^2/(4*i)) (insert (i,j,0,0)
      (insert (i,j,0,-4*j^3/(i^2))
        ((i*j).natAbs.divisors.biUnion (fun k => {g i j k,g i j (-(k:ℤ))})))))
  have hsub : ((I ×ˢ I ×ˢ I ×ˢ I).filter (fun x => dualD x = 0)) ⊆
      (I ×ˢ I).biUnion f := by
    rintro ⟨a,b,c,d⟩ hx
    obtain ⟨hi,h⟩ := mem_filter.mp hx
    obtain ⟨ha,h1⟩ := mem_product.mp hi
    obtain ⟨hb,h2⟩ := mem_product.mp h1
    obtain ⟨hc,hd⟩ := mem_product.mp h2
    change disc a (3*b) (3*c) d = 0 at h
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b = 0
      · subst b
        exact mem_biUnion.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,mem_insert_self ..⟩
      have he : 3*c^2/(4*b) = d := by
        apply Int.ediv_eq_of_eq_mul_right (mul_ne_zero (by decide) hb0)
        apply mul_left_cancel₀ (mul_ne_zero (show (27:ℤ) ≠ 0 by decide) (pow_ne_zero 2 hb0))
        unfold disc at h
        linear_combination h
      refine mem_biUnion.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,?_⟩
      simp only [f,mem_insert]
      exact .inr (.inl (by rw [he]))
    by_cases hc0 : c = 0
    · subst c
      refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
      simp only [f,mem_insert]
      refine .inr (.inr ?_)
      by_cases hd0 : d = 0
      · exact .inl (by rw [hd0])
      have he : -4*b^3/a^2 = d := by
        apply Int.ediv_eq_of_eq_mul_right (pow_ne_zero 2 ha0)
        apply mul_left_cancel₀ (mul_ne_zero (show (27:ℤ) ≠ 0 by decide) hd0)
        unfold disc at h
        linear_combination h
      exact .inr (.inl (by rw [he]))
    obtain ⟨r,hr,he⟩ := root h
    have hac := mul_ne_zero ha0 hc0
    have hk : b-r ≠ 0 := fun hz => hac (by rw [hr,hz,zero_mul])
    have hg : g a c (b-r) = (a,b,c,d) := by
      have heq : (b-r + a*c/(b-r))/2 = b := by
        rw [Int.ediv_eq_of_eq_mul_right hk hr]
        exact Int.ediv_eq_of_eq_mul_right (by decide) (by ring)
      dsimp [g]
      rw [heq, sub_sub_cancel]
      have hv : (2*(b^2-a*c)*r - 2*b^3 + 3*a*b*c)/a^2 = d := by
        apply Int.ediv_eq_of_eq_mul_right (pow_ne_zero 2 ha0)
        linear_combination he
      rw [hv]
    refine mem_biUnion.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,?_⟩
    simp only [f,mem_insert]
    refine .inr (.inr (.inr (.inr (mem_biUnion.mpr ⟨(b-r).natAbs, ?_, ?_⟩))))
    · exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨b+r,hr⟩,
        Int.natAbs_ne_zero.mpr hac⟩
    · rw [mem_insert,mem_singleton]
      rcases Int.natAbs_eq (b-r) with hpos | hneg
      · exact .inl (hg.symm.trans (congrArg (g a c) hpos))
      · exact .inr (hg.symm.trans (congrArg (g a c) hneg))
  refine (card_le_card hsub).trans ?_
  rw [← card_product]
  apply card_biUnion_le_card_mul
  rintro ⟨i,j⟩ hx
  obtain ⟨hi,hj⟩ := mem_product.mp hx
  dsimp [f]
  refine (four_insert _ _ _ _ _).trans (Nat.add_le_add_right ?_ _)
  refine (card_biUnion_le_card_mul _ _ 2 ?_).trans
    (Nat.mul_le_mul_right 2 (hm i hi j hj))
  intro k _
  exact (card_insert_le _ _).trans (by rw [card_singleton])

end DualZero

theorem dual_zero : ∀ᶠ t : ℕ in atTop, ∀ H : ℕ, H ≤ t^900 →
    (((freq H).filter (fun y => dualD y = 0)).card : ℝ) ≤ (t:ℝ) * (H:ℝ)^2 := by
  filter_upwards [small_tau_mul 1800 36, eventually_ge_atTop 72] with t ht ht' H hH
  by_cases h0 : H = 0
  · subst H
    simp [freq, show (0 : ℤ × ℤ × ℤ × ℤ) = (0,0,0,0) from rfl]
  let I := Icc (-(H:ℤ)) (H:ℤ)
  have hs : ∀ a ∈ I, a.natAbs ≤ H := by
    intro a ha
    unfold I at ha
    rw [mem_Icc] at ha
    omega
  have hc : I.card ≤ 3*H := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hdiv : ∀ a ∈ I, ∀ c ∈ I, (a*c).natAbs.divisors.card ≤ t / 36 := by
    intro a ha c hc'
    have hle : (a*c).natAbs ≤ t^1800 := by
      rw [Int.natAbs_mul,show 1800 = 900+900 from rfl,pow_add]
      exact Nat.mul_le_mul ((hs a ha).trans hH) ((hs c hc').trans hH)
    have := ht _ hle
    omega
  have hle : ((freq H).filter (fun y => dualD y = 0)).card ≤ t * H^2 := calc
    _ ≤ ((I ×ˢ I ×ˢ I ×ˢ I).filter (fun y => dualD y = 0)).card :=
      card_le_card (filter_subset_filter _ (erase_subset ..))
    _ ≤ I.card * I.card * (t/36 * 2 + 4) := DualZero.bound I _ hdiv
    _ ≤ 3*H * (3*H) * (t/36 * 2 + 4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hc)
    _ = (9 * (t/36 * 2 + 4)) * H^2 := by ring
    _ ≤ t * H^2 := Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hle

end Cb

/-! ## Summing with the common divisor of the four coordinates -/

namespace Cb
open Finset Filter

namespace Content

private lemma in_freq {H : ℕ} {a b c d : ℤ} :
    (a,b,c,d) ∈ freq H ↔ ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
      a.natAbs ≤ H ∧ b.natAbs ≤ H ∧ c.natAbs ≤ H ∧ d.natAbs ≤ H := by
  simp only [freq, mem_erase, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    mem_product, mem_Icc]
  omega

private lemma divide {H k : ℕ} {a b c d : ℤ}
    (h : ((k : ℤ)*a,(k : ℤ)*b,(k : ℤ)*c,(k : ℤ)*d) ∈ freq H) :
    k ∈ Icc 1 H ∧ (a,b,c,d) ∈ freq (H / k) := by
  rw [in_freq] at h ⊢
  have hk : k ≠ 0 := by rintro rfl; simp at h
  simp only [mul_eq_zero, Nat.cast_eq_zero, hk, false_or, Int.natAbs_mul, Int.natAbs_natCast] at h
  have kp := Nat.pos_of_ne_zero hk
  have aux (n : ℕ) (hn : k*n ≤ H) : n ≤ H / k :=
    (Nat.le_div_iff_mul_le kp).mpr (by rwa [mul_comm])
  have ha := aux _ h.2.1
  have hb := aux _ h.2.2.1
  have hc := aux _ h.2.2.2.1
  have hd := aux _ h.2.2.2.2
  have h1 : 1 ≤ H / k := by omega
  exact ⟨mem_Icc.mpr ⟨kp, by simpa using (Nat.le_div_iff_mul_le kp).mp h1⟩, h.1, ha, hb, hc, hd⟩

private lemma harmonic_bound {H t : ℕ} (ht : 901 ≤ t) (hH : H ≤ t^900) :
    (∑ k ∈ Icc 1 H, (k:ℝ)⁻¹) ≤ (t:ℝ)^2 := by
  by_cases hh : H = 0
  · simp [hh]
  have h := harmonic_le_one_add_log H
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  have hl := Real.log_le_log (show (0:ℝ) < H by positivity)
    (show (H:ℝ) ≤ (t:ℝ)^900 by exact_mod_cast hH)
  rw [Real.log_pow] at hl
  norm_num at hl
  have ht' : (901:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [Real.log_le_self (show (0:ℝ) ≤ t by positivity)]

/- Scale out the content. The vanishing condition is homogeneous of degree four. -/
private lemma weighted (Q : ℤ → Prop) [DecidablePred Q]
    (hQ : ∀ k z : ℤ, k ≠ 0 → Q (k^4*z) → Q z)
    {H t m : ℕ} (ht : 901 ≤ t) (hH : H ≤ t^900) (hm : 2 ≤ m)
    (hc : ∀ J : ℕ, J ≤ H →
      (((freq J).filter (fun x => Q (dualD x))).card : ℝ) ≤ (t:ℝ) * (J:ℝ)^m) :
    (∑ y ∈ freq H with Q (dualD y), (cont4 y:ℝ)) ≤ (t:ℝ)^3 * (H:ℝ)^m := by
  let S (J : ℕ) := (freq J).filter fun y => Q (dualD y)
  let f (k : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :=
    ((k:ℤ)*x.1, (k:ℤ)*x.2.1, (k:ℤ)*x.2.2.1, (k:ℤ)*x.2.2.2)
  have extract : ∀ x ∈ S H, ∀ k, cont4 x = k →
      k ∈ Icc 1 H ∧ x ∈ (S (H/k)).image (f k) := by
    rintro ⟨w,x,y,z⟩ hs k he
    have hd : k ∣ cont4 (w,x,y,z) := he ▸ dvd_refl _
    simp only [cont4, Nat.dvd_gcd_iff, ← Int.natCast_dvd] at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := hd
    obtain ⟨h,hq⟩ := mem_filter.mp hs
    obtain ⟨hk,hf⟩ := divide h
    refine ⟨hk, mem_image.mpr ⟨(a,b,c,d), mem_filter.mpr ⟨hf, ?_⟩, rfl⟩⟩
    apply hQ (k:ℤ) _ (by have := (mem_Icc.mp hk).1; omega)
    convert hq using 1
    unfold dualD disc
    ring
  have hmapped : ∀ x ∈ S H, cont4 x ∈ Icc 1 H := fun x hx => (extract x hx _ rfl).1
  rw [← sum_fiberwise_of_maps_to' hmapped (fun k => (k:ℝ))]
  calc
    _ ≤ ∑ k ∈ Icc 1 H, (t:ℝ) * (H:ℝ)^m * (k:ℝ)⁻¹ := by
      refine sum_le_sum fun k hk => ?_
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have hk0 : 0 < (k:ℝ) := by linarith
      have hs : (S H).filter (fun x => cont4 x = k) ⊆ (S (H/k)).image (f k) := by
        intro x hx
        obtain ⟨ha, he⟩ := mem_filter.mp hx
        exact (extract x ha k he).2
      have hcard := (card_le_card hs).trans card_image_le
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((S (H/k)).card:ℝ) * k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hk0.le
        _ ≤ ((t:ℝ) * ((H/k:ℕ):ℝ)^m) * k :=
          mul_le_mul_of_nonneg_right (hc _ (Nat.div_le_self H k)) hk0.le
        _ ≤ (t:ℝ) * ((H:ℝ)/k)^m * k := by gcongr; exact Nat.cast_div_le
        _ ≤ _ := by
          rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) hk0, mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 hm) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (harmonic_bound ht hH)
        (show 0 ≤ (t:ℝ) * (H:ℝ)^m by positivity)).trans_eq (by ring)

end Content

theorem freq_weighted : ∀ᶠ t : ℕ in Filter.atTop, ∀ H : ℕ, H ≤ t^900 →
    (∑ y ∈ freq H, (cont4 y:ℝ)) ≤ (t:ℝ)^3 * (H:ℝ)^4 := by
  filter_upwards [eventually_ge_atTop 901] with t ht H hH
  have hcard : ∀ J : ℕ, J ≤ H → ((freq J).card:ℝ) ≤ (t:ℝ) * (J:ℝ)^4 := by
    intro J _
    by_cases hj : J = 0
    · simp [hj, freq, show (0 : ℤ × ℤ × ℤ × ℤ) = (0,0,0,0) from rfl]
    have h : (freq J).card ≤ (3*J)^4 := by
      unfold freq
      refine card_erase_le.trans ?_
      rw [show (3*J)^4 = (3*J) * ((3*J) * ((3*J)*(3*J))) by ring]
      simp only [card_product, Int.card_Icc]
      gcongr <;> omega
    have hr : ((freq J).card:ℝ) ≤ (3*(J:ℝ))^4 := by exact_mod_cast h
    rw [mul_pow] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (by norm_num; exact_mod_cast (show 81 ≤ t by omega))
      (by positivity))
  simpa using Content.weighted (fun _ => True) (by simp) ht hH (by decide : 2 ≤ 4)
    (by simpa using hcard)

theorem zero_weighted : ∀ᶠ t : ℕ in Filter.atTop, ∀ H : ℕ, H ≤ t^900 →
    (∑ y ∈ freq H with dualD y = 0, (cont4 y:ℝ)) ≤ (t:ℝ)^3 * (H:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 901, dual_zero] with t ht h H hH
  exact Content.weighted (· = 0) (fun k z hk he =>
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hk)) ht hH le_rfl
    (fun J hJ => h J (hJ.trans hH))

end Cb

/-! ## Averaging the Fourier estimate over moduli -/

namespace Cb
open Finset Filter

noncomputable def specNorm (q : ℕ) (y : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ‖spec4 q ZMod.stdAddChar (mod4 q y)‖

namespace Spectral

/- Each gcd fibre for d contains at most Q / d positive multiples of d. -/
private lemma sum_gcd {Q n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hs : ∀ q ∈ S, q ≠ 0 ∧ q ≤ Q) :
    ∑ q ∈ S, q.gcd n ≤ Q * n.divisors.card := by
  have h : ∀ q ∈ S, q.gcd n ∈ n.divisors :=
    fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn⟩
  rw [← sum_fiberwise_of_maps_to' (s := S) (t := n.divisors)
    (g := fun q : ℕ => q.gcd n) h (fun d => d)]
  calc
    _ ≤ ∑ _d ∈ n.divisors, Q := by
      refine sum_le_sum fun d _ => ?_
      have hd : S.filter (fun q => q.gcd n = d) ⊆
          (range Q.succ).filter (fun q => q ≠ 0 ∧ d ∣ q) := by
        intro q hq
        obtain ⟨hm, he⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs q hm).2),
          (hs q hm).1, he ▸ Nat.gcd_dvd_left q n⟩
      have hc := card_le_card hd
      rw [Nat.card_multiples'] at hc
      rw [sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma dual_bound {H t : ℕ} (ht : 486 ≤ t) (hH : H ≤ t^900)
    {y : ℤ × ℤ × ℤ × ℤ} (hy : y ∈ freq H) : (dualD y).natAbs ≤ t^4000 := by
  rcases y with ⟨a,b,c,d⟩
  have hh := (mem_erase.mp hy).2
  simp only [mem_product, mem_Icc] at hh
  have ha : a.natAbs ≤ H := by omega
  have hb : b.natAbs ≤ H := by omega
  have hc : c.natAbs ≤ H := by omega
  have hd : d.natAbs ≤ H := by omega
  simp only [dualD, disc]
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _) _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow]
  calc
    _ ≤ (3*H)^2 * (3*H)^2 + 18*H*(3*H)*(3*H)*H + 4*H*(3*H)^3 +
        4*(3*H)^3*H + 27*H^2*H^2 := by norm_num; gcongr
    _ = 486 * H^4 := by ring
    _ ≤ t * (t^900)^4 := by gcongr
    _ = t^3601 := by rw [← pow_mul, ← pow_succ']
    _ ≤ t^4000 := pow_le_pow_right₀ ((show 1 ≤ 486 by decide).trans ht) (by decide)

private lemma per_freq {Q H t : ℕ} {S : Finset ℕ} (ht : 486 ≤ t) (hH : H ≤ t^900)
    (hQ : Q ≤ t^1861) (hs : ∀ q ∈ S, q ≤ Q ∧ Squarefree q ∧ q.Coprime 6)
    (hτ : ∀ n : ℕ, n ≤ t^4000 → n.divisors.card ≤ t)
    {y : ℤ × ℤ × ℤ × ℤ} (hy : y ∈ freq H) :
    (∑ q ∈ S, specNorm q y) ≤ (t:ℝ)^2 * (Q:ℝ)^2 * cont4 y +
      (if dualD y = 0 then (t:ℝ) * (Q:ℝ)^3 * cont4 y else 0) := by
  have hpos : 0 < cont4 y := by
    apply Nat.pos_of_ne_zero
    simpa only [cont4, ne_eq, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero] using (mem_erase.mp hy).1
  have hS : ∀ q ∈ S, q ≠ 0 ∧ q ≤ Q := fun q hq => ⟨(hs q hq).2.1.ne_zero, (hs q hq).1⟩
  have hg : (∑ q ∈ S, (Nat.gcd q (dualD y).natAbs:ℝ)) ≤
      (Q:ℝ) * t + (if dualD y = 0 then (Q:ℝ)^2 else 0) := by
    by_cases hz : dualD y = 0
    · rw [if_pos hz, hz]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have hc : S.card ≤ Q := by
        have : S ⊆ Icc 1 Q := fun q hq =>
          mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hS q hq).1, (hS q hq).2⟩
        simpa using card_le_card this
      simp only [Int.natAbs_zero, Nat.gcd_zero_right]
      calc
        _ ≤ ∑ _q ∈ S, (Q:ℝ) := sum_le_sum fun q hq => Nat.cast_le.mpr (hS q hq).2
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul, sq]; gcongr
    · rw [if_neg hz, add_zero]
      have ha : (dualD y).natAbs ≠ 0 := by simpa using hz
      exact_mod_cast (sum_gcd ha hS).trans (Nat.mul_le_mul_left Q (hτ _ (dual_bound ht hH hy)))
  calc
    _ ≤ ∑ q ∈ S, (t:ℝ) * Q * (Nat.gcd q (dualD y).natAbs:ℝ) * cont4 y := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqQ, hf, hc⟩ := hs q hq
      let : NeZero q := ⟨hf.ne_zero⟩
      rw [specNorm, dif_neg hf.ne_zero]
      refine (norm_spec4_le hf hc ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q) y).trans ?_
      have ht' := (show 1 ≤ 486 by decide).trans ht
      have hd := hτ q (hqQ.trans (hQ.trans
        (pow_le_pow_right₀ ht' (by decide))))
      have hg' := Nat.gcd_le_right q hpos
      gcongr
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
        (show 0 ≤ (t:ℝ)*Q by positivity)) (Nat.cast_nonneg (cont4 y))).trans_eq ?_
      split_ifs <;> ring

end Spectral

/- Sum over the moduli first, separating the singular dual frequencies as in
Taniguchi and Thorne, arXiv:1707.01850, §4. The transform here is unnormalised. -/
theorem spectral_sum :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ (Q H : ℕ) (S : Finset ℕ), Q ≤ t^1861 → H ≤ t^900 →
    (∀ q ∈ S, q ≤ Q ∧ Squarefree q ∧ q.Coprime 6) →
    (∑ q ∈ S, ∑ y ∈ freq H, specNorm q y) ≤
      (t:ℝ)^5 * (Q:ℝ)^2 * (H:ℝ)^4 + (t:ℝ)^4 * (Q:ℝ)^3 * (H:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 486, small_tau 4000, freq_weighted, zero_weighted]
    with t ht hτ hh h0 Q H S hQ hH hs
  rw [sum_comm]
  refine (sum_le_sum (fun y hy => Spectral.per_freq ht hH hQ hs hτ hy)).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hh H hH)
    (show 0 ≤ (t:ℝ)^2 * (Q:ℝ)^2 by positivity))
    (mul_le_mul_of_nonneg_left (h0 H hH)
    (show 0 ≤ (t:ℝ) * (Q:ℝ)^3 by positivity))).trans_eq ?_
  ring

end Cb

/-! ## Smoothing by a finite product of intervals -/

namespace Cb

noncomputable def expo {α : Type} (S : Finset α) (f : α → ℤ × ℤ × ℤ × ℤ)
    (q : ℕ) [NeZero q] (y : ZMod q × ZMod q × ZMod q × ZMod q) : ℂ :=
  ∑ w ∈ S, ZMod.stdAddChar (-(pair4 (mod4 q (f w)) y))

noncomputable def noise (k h : ℕ) : Finset (Fin k → ℤ × ℤ × ℤ × ℤ) :=
  Fintype.piFinset (fun _ => cube 0 h)

noncomputable def smooth (u : ℤ × ℤ × ℤ × ℤ) (L k h : ℕ) :=
  cube u (L+k*h) ×ˢ noise k h

def unsmooth {k : ℕ} (w : (ℤ × ℤ × ℤ × ℤ) × (Fin k → ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  w.1 - ∑ i, w.2 i

end Cb

namespace Cb

open Finset

namespace SCover

lemma shift {L k h : ℕ} {u x : ℤ} {v : Fin k → ℤ} (hx : u ≤ x ∧ x < u + L)
    (hv : ∀ i, 0 ≤ v i ∧ v i < h) :
    u ≤ x + ∑ i, v i ∧ x + ∑ i, v i < u + (↑(L+k*h) : ℤ) := by
  have lo := sum_nonneg (s := univ) fun i _ => (hv i).1
  have hi : ∑ i, v i ≤ (k : ℤ) * h := by
    simpa using sum_le_sum (s := univ) (f := v) (g := fun _ => (h : ℤ))
      fun i _ => (hv i).2.le
  push_cast
  omega

lemma shift_mem {u x : ℤ × ℤ × ℤ × ℤ} {L k h : ℕ} {v : Fin k → ℤ × ℤ × ℤ × ℤ}
    (hx : x ∈ cube u L) (hv : v ∈ noise k h) :
    x + ∑ i, v i ∈ cube u (L + k*h) := by
  simp only [noise, Fintype.mem_piFinset, cube, mem_product, mem_Ico, Prod.fst_zero,
    Prod.snd_zero, zero_add, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum] at hv hx ⊢
  exact ⟨shift hx.1 (fun i => (hv i).1), shift hx.2.1 (fun i => (hv i).2.1),
    shift hx.2.2.1 (fun i => (hv i).2.2.1), shift hx.2.2.2 (fun i => (hv i).2.2.2)⟩

lemma cube_card (u : ℤ × ℤ × ℤ × ℤ) (L : ℕ) : (cube u L).card = L^4 := by
  simp only [cube, card_product, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  ring

end SCover

theorem smooth_cover (u : ℤ × ℤ × ℤ × ℤ) (L k h : ℕ)
    (p : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred p] :
    ((cube u L).filter p).card * (noise k h).card ≤
      ((smooth u L k h).filter (fun w => p (unsmooth w))).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun w => (w.1 + ∑ i, w.2 i, w.2)) ?_ ?_
  · intro w hw
    obtain ⟨hx,hv⟩ := mem_product.mp hw
    obtain ⟨hc,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨SCover.shift_mem hc hv,hv⟩,
      by simpa only [unsmooth, add_sub_cancel_right] using hp⟩
  · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ e
    obtain rfl := congrArg Prod.snd e
    exact Prod.ext (add_right_cancel (congrArg Prod.fst e)) rfl

theorem smooth_card (u : ℤ × ℤ × ℤ × ℤ) (L k h : ℕ) :
    (smooth u L k h).card = (L+k*h)^4 * (noise k h).card := by
  rw [smooth, card_product, SCover.cube_card]

theorem noise_pos (k h : ℕ) (hh : 0 < h) : 0 < (noise k h).card := by
  refine card_pos.mpr (Fintype.piFinset_nonempty.mpr fun _ => card_pos.mp ?_)
  rw [SCover.cube_card]
  exact pow_pos hh _

end Cb

namespace Cb
namespace Decay

open Finset

variable {q : ℕ} [NeZero q]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos704.erdos_704.variants.davies_lower.R1.H3.R1.H2.lean#L5233-L5266 (via LTS Wiki)
theorem chord_lower (k : ZMod q) :
    4*(k.valMinAbs.natAbs:ℝ)/q ≤ ‖ZMod.stdAddChar k-1‖ := by
  let z := k.valMinAbs
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hzabs : |(z:ℝ)|=(z.natAbs:ℝ) := by
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  have hz : |(z:ℝ)| ≤ (q:ℝ)/2 := by
    rw [hzabs]
    have h := k.natAbs_valMinAbs_le
    have hn : 2*z.natAbs ≤ q := by dsimp [z]; omega
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : z.natAbs*2≤q))
  let x : ℝ := Real.pi*(z:ℝ)/q
  have hax : |x| = Real.pi * |(z:ℝ)| / q := by simp [x, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hang : |x| ≤ Real.pi/2 := by
    rw [hax, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hchar : ZMod.stdAddChar k = Complex.exp (Complex.I*(2*x : ℝ)) := by
    rw [← k.coe_valMinAbs, ZMod.stdAddChar_coe]
    congr 1
    dsimp [x,z]
    push_cast
    ring
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := Real.mul_abs_le_abs_sin hang
  rw [hax] at h
  have hiden : 2 / Real.pi * (Real.pi * |(z:ℝ)| / q) = 2 * |(z:ℝ)|/q := by field_simp
  rw [hiden] at h
  rw [hzabs] at h
  simp only [mul_div_cancel_left₀ x (by norm_num : (2:ℝ)≠0), Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*(z.natAbs:ℝ)/q ≤ 2*|Real.sin x|
  calc _ = 2*(2*(z.natAbs:ℝ)/q) := by ring
       _ ≤ _ := by linarith

theorem small_sum {d : ℕ} (hd : 0 < d) (h : ℕ) {y : ZMod q}
    (hy : q / d < y.valMinAbs.natAbs) :
    ‖∑ i ∈ Ico (0 : ℤ) h, ZMod.stdAddChar ((i : ZMod q) * y)‖ ≤ (d : ℝ) := by
  let w := ZMod.stdAddChar y
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have he : (∑ i ∈ Ico (0 : ℤ) h, ZMod.stdAddChar ((i : ZMod q) * y)) =
      ∑ j ∈ range h, w ^ j := by
    rw [Int.Ico_eq_finset_map, sum_map, sub_zero, Int.toNat_natCast]
    refine sum_congr rfl fun j _ => ?_
    change ZMod.stdAddChar (((0 + (j : ℤ) : ℤ) : ZMod q) * y) = _
    rw [zero_add, Int.cast_natCast, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have geom : ‖∑ j ∈ range h, w^j‖ * ‖w-1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    simpa [norm_pow, hw, one_add_one_eq_two] using norm_sub_le (w^h) (1 : ℂ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hdq : (q : ℝ) < (y.valMinAbs.natAbs : ℝ) * d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp hy
  have hlt : 2 < (d : ℝ) * ‖w-1‖ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (chord_lower y) (by positivity : 0 ≤ (d : ℝ)))
    rw [← mul_div_assoc, lt_div_iff₀ hq]
    linarith
  rw [he]
  exact (lt_of_mul_lt_mul_right (geom.trans_lt hlt) (norm_nonneg _)).le

theorem sum_bound {α : Type} (s : Finset α) (g : α → ZMod q) :
    ‖∑ x ∈ s, ZMod.stdAddChar (g x)‖ ≤ (s.card : ℝ) := by
  simpa only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
    using norm_sum_le s (fun x => ZMod.stdAddChar (g x))

theorem high_coord {Q H : ℕ} {a b c d : ZMod Q}
    (hy : (a,b,c,d) ≠ (0 : ZMod Q × ZMod Q × ZMod Q × ZMod Q))
    (hn : (a,b,c,d) ∉ (freq H).image (mod4 Q)) :
    H < a.valMinAbs.natAbs ∨ H < b.valMinAbs.natAbs ∨
      H < c.valMinAbs.natAbs ∨ H < d.valMinAbs.natAbs := by
  by_contra! hs
  let z := (a.valMinAbs, b.valMinAbs, c.valMinAbs, d.valMinAbs)
  have hm : mod4 Q z = (a,b,c,d) := by simp [mod4, z]
  apply hn
  refine mem_image.mpr ⟨z, mem_erase.mpr ⟨?_, ?_⟩, hm⟩
  · intro he
    apply hy
    rw [← hm, he]
    simp [mod4]
  · simp only [z, mem_product, mem_Icc]
    obtain ⟨ha,hb,hc,hd⟩ := hs
    omega

/-- Four independent interval sums, one having a large frequency. -/
theorem cube_decay (h r : ℕ) (hr : 0 < r) (y : ZMod q × ZMod q × ZMod q × ZMod q)
    (hy : y ≠ 0) (hn : y ∉ (freq (q / r)).image (mod4 q)) :
    ‖∑ x ∈ cube 0 h, ZMod.stdAddChar (pair4 (mod4 q x) y)‖ ≤ (r : ℝ) * h^3 := by
  rcases y with ⟨a,b,c,d⟩
  let f := fun y : ZMod q => ∑ i ∈ Ico (0 : ℤ) h, ZMod.stdAddChar ((i : ZMod q) * y)
  have hf (y : ZMod q) : ‖f y‖ ≤ (h : ℝ) := by
    simpa [Int.card_Ico, f] using sum_bound (Ico (0 : ℤ) h) (fun i => (i : ZMod q) * y)
  have hsmall {y : ZMod q} (h' : q / r < y.valMinAbs.natAbs) : ‖f y‖ ≤ (r : ℝ) :=
    small_sum hr h h'
  have he : (∑ x ∈ cube 0 h, ZMod.stdAddChar (pair4 (mod4 q x) (a,b,c,d))) =
      f a * (f b * (f c * f d)) := by
    simp only [cube, sum_product, Prod.fst_zero, Prod.snd_zero, zero_add, mod4, pair4,
      AddChar.map_add_eq_mul, mul_assoc, ← mul_sum, ← sum_mul, f]
  rw [he, norm_mul, norm_mul, norm_mul]
  rcases high_coord hy hn with ha | hb | hc | hd
  · grw [hsmall ha, hf b, hf c, hf d]
    exact le_of_eq (by ring)
  · grw [hf a, hsmall hb, hf c, hf d]
    exact le_of_eq (by ring)
  · grw [hf a, hf b, hsmall hc, hf d]
    exact le_of_eq (by ring)
  · grw [hf a, hf b, hf c, hsmall hd]
    exact le_of_eq (by ring)

theorem factor_decay (u : ℤ × ℤ × ℤ × ℤ) (L k h : ℕ)
    (y : ZMod q × ZMod q × ZMod q × ZMod q) :
    expo (smooth u L k h) unsmooth q y =
      (∑ x ∈ cube u (L+k*h), ZMod.stdAddChar (-(pair4 (mod4 q x) y))) *
      (∑ x ∈ cube 0 h, ZMod.stdAddChar (pair4 (mod4 q x) y))^k := by
  let f := fun x : ℤ × ℤ × ℤ × ℤ => pair4 (mod4 q x) y
  have hsub (x z : ℤ × ℤ × ℤ × ℤ) : -f (x-z) = -f x + f z := by
    simp only [f, pair4, mod4, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  have hs (x : ℤ × ℤ × ℤ × ℤ) (v : Fin k → ℤ × ℤ × ℤ × ℤ) (s : Finset (Fin k)) :
      ZMod.stdAddChar (-(f (x - ∑ i ∈ s, v i))) =
        ZMod.stdAddChar (-f x) * ∏ i ∈ s, ZMod.stdAddChar (f (v i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sub_add_eq_sub_sub_swap, hsub, AddChar.map_add_eq_mul, ih,
        prod_insert hi]
      ring
  rw [expo, smooth, sum_product, sum_pow', sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  exact hs x v univ

theorem smooth_decay (u : ℤ × ℤ × ℤ × ℤ) (L k h r : ℕ) (hr : 0 < r)
    (b : ℝ) (hb : (r : ℝ) ≤ (h : ℝ) * b)
    (y : ZMod q × ZMod q × ZMod q × ZMod q)
    (hy : y ≠ 0) (hn : y ∉ (freq (q / r)).image (mod4 q)) :
    ‖expo (smooth u L k h) unsmooth q y‖ ≤ ((smooth u L k h).card : ℝ) * b^k := by
  have hc : (r : ℝ) * h^3 ≤ ((cube 0 h).card : ℝ) * b := by
    simp only [cube, card_product, Prod.fst_zero, Prod.snd_zero, zero_add, Int.card_Ico,
      sub_zero, Int.toNat_natCast, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (h : ℝ)^3)).trans (le_of_eq (by ring))
  rw [factor_decay, norm_mul, norm_pow]
  refine (mul_le_mul (sum_bound (cube u (L+k*h)) (fun x => -(pair4 (mod4 q x) y)))
    (pow_le_pow_left₀ (norm_nonneg _) ((cube_decay h r hr y hy hn).trans hc) k)
    (by positivity) (by positivity)).trans ?_
  simp only [smooth, noise, card_product, Fintype.card_piFinset_const, Nat.cast_mul,
    Nat.cast_pow, mul_pow, mul_assoc]
  exact le_rfl

end Decay

theorem expo_decay (t q : ℕ) [NeZero q] (ht : 1 ≤ t) (u : ℤ × ℤ × ℤ × ℤ)
    (y : ZMod q × ZMod q × ZMod q × ZMod q) (hy : y ≠ 0)
    (hn : y ∉ (freq (q / t^970)).image (mod4 q)) :
    ‖expo (smooth u (t^984) 1024 (t^980)) unsmooth q y‖ ≤
      ((smooth u (t^984) 1024 (t^980)).card:ℝ) * (1 / (t:ℝ)^10240) := by
  have ht' : 0 < t := ht
  have hb : ((t^970 : ℕ) : ℝ) ≤ ((t^980 : ℕ) : ℝ) * (1 / (t:ℝ)^10) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add]
  have h := Decay.smooth_decay u (t^984) 1024 (t^980) (t^970) (by positivity)
    (1 / (t:ℝ)^10) hb y hy hn
  rw [one_div_pow, ← pow_mul] at h
  exact h

end Cb

/-! ## Fourier inversion and the two frequency ranges -/

namespace Cb
open Finset
namespace Inversion

variable {q : ℕ} [NeZero q]

lemma kernel4 (x z : ZMod q × ZMod q × ZMod q × ZMod q) :
    ∑ y, ZMod.stdAddChar (pair4 x y) * ZMod.stdAddChar (-(pair4 z y)) =
      if x = z then (q:ℂ)^4 else 0 := by
  have phase (y : ZMod q × ZMod q × ZMod q × ZMod q) :
      ZMod.stdAddChar (pair4 x y) * ZMod.stdAddChar (-(pair4 z y)) =
      ZMod.stdAddChar (y.1 * (x.1-z.1)) * (ZMod.stdAddChar (y.2.1 * (x.2.1-z.2.1)) *
      (ZMod.stdAddChar (y.2.2.1 * (x.2.2.1-z.2.2.1)) *
      ZMod.stdAddChar (y.2.2.2 * (x.2.2.2-z.2.2.2)))) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    unfold pair4
    ring
  simp_rw [phase, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  simp only [Prod.ext_iff, ite_and, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  simp [pow_succ, mul_assoc]
  split_ifs <;> rfl

lemma detect (w : ℤ × ℤ × ℤ × ℤ) :
    ∑ y, spec4 q ZMod.stdAddChar y * ZMod.stdAddChar (-(pair4 (mod4 q w) y)) =
      if q ∣ (D w).natAbs then (q:ℂ)^4 else 0 := by
  have hd : D (mod4 q w) = 0 ↔ q ∣ (D w).natAbs := by
    have h : D (mod4 q w) = ((D w : ℤ) : ZMod q) := by simp [D, disc, mod4]
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  unfold spec4
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp_rw [sum_ite_irrel, sum_const_zero, kernel4]
  rw [sum_eq_single_of_mem (mod4 q w) (mem_univ _)]
  · simp [hd]
  · intro x _ hx
    simp [hx]

variable {α : Type} (S : Finset α) (f : α → ℤ × ℤ × ℤ × ℤ)

lemma invert (hs : Squarefree q) (hc : q.Coprime 6) :
    ∑ y ∈ univ.erase 0, spec4 q ZMod.stdAddChar y * expo S f q y =
      (((S.filter (fun w => q ∣ (D (f w)).natAbs)).card : ℂ) -
        (rho q : ℂ) * S.card) * (q:ℂ)^4 := by
  have total :
      ∑ y, spec4 q ZMod.stdAddChar y * expo S f q y =
        ((S.filter (fun w => q ∣ (D (f w)).natAbs)).card : ℂ) * (q:ℂ)^4 := by
    unfold expo
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [detect]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hz : expo S f q 0 = (S.card : ℂ) := by
    simp [expo, pair4, AddChar.map_zero_eq_one]
  rw [← sum_erase_add _ _ (mem_univ 0), spec4_zero hs hc _ (ZMod.isPrimitive_stdAddChar q),
    hz] at total
  rw [eq_sub_of_add_eq total]
  ring

lemma card4 (s : Finset (ZMod q × ZMod q × ZMod q × ZMod q)) :
    (s.card : ℝ) ≤ (q:ℝ)^4 := by
  calc
    _ ≤ (Fintype.card (ZMod q × ZMod q × ZMod q × ZMod q) : ℝ) :=
      Nat.cast_le.mpr (card_le_univ s)
    _ = _ := by simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]; ring

lemma spec4_triv (y : ZMod q × ZMod q × ZMod q × ZMod q) :
    ‖spec4 q ZMod.stdAddChar y‖ ≤ (q:ℝ)^4 := by
  unfold spec4
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]
  exact card4 _

end Inversion

open Inversion

theorem inversion_bound {α : Type} (S : Finset α) (f : α → ℤ × ℤ × ℤ × ℤ)
    {q : ℕ} [NeZero q] (hs : Squarefree q) (hc : q.Coprime 6) (H : ℕ) (eps : ℝ)
    (he : 0 ≤ eps) (ht : ∀ y : ZMod q × ZMod q × ZMod q × ZMod q, y ≠ 0 →
      y ∉ (freq H).image (mod4 q) → ‖expo S f q y‖ ≤ S.card * eps) :
    |((S.filter (fun w => q ∣ (D (f w)).natAbs)).card : ℝ) - rho q * S.card| ≤
      (S.card : ℝ) * ((∑ y ∈ freq H, ‖spec4 q ZMod.stdAddChar (mod4 q y)‖) /
        (q : ℝ)^4 + (q : ℝ)^4 * eps) := by
  let T := (freq H).image (mod4 q)
  let U := (univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).erase 0
  let F := spec4 q ZMod.stdAddChar
  have low : (∑ y ∈ U, if y ∈ T then ‖F y‖ else 0) ≤
      ∑ y ∈ freq H, ‖F (mod4 q y)‖ := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ y ∈ T, ‖F y‖ :=
        sum_le_sum_of_subset_of_nonneg (fun _ hy => (mem_filter.mp hy).2) (by intros; positivity)
      _ ≤ _ := sum_image_le_of_nonneg (fun _ _ => norm_nonneg _)
  have bound (y) (hy : y ∈ U) :
      ‖F y * expo S f q y‖ ≤
        (if y ∈ T then ‖F y‖ else 0) * S.card + (q:ℝ)^4 * (S.card * eps) := by
    rw [norm_mul]
    split_ifs with h
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
      unfold expo
      exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
    · rw [zero_mul, zero_add]
      exact mul_le_mul (spec4_triv y) (ht y (mem_erase.mp hy).1 h) (norm_nonneg _) (by positivity)
  have hq : 0 < (q : ℝ)^4 := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) 4
  rw [← mul_le_mul_iff_left₀ hq]
  calc
    _ = ‖∑ y ∈ U, F y * expo S f q y‖ := by
      dsimp [U, F]
      rw [invert S f hs hc, norm_mul, norm_pow, Complex.norm_natCast]
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum bound
    _ = (∑ y ∈ U, if y ∈ T then ‖F y‖ else 0) * S.card +
        U.card * ((q:ℝ)^4 * (S.card * eps)) := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ (∑ y ∈ freq H, ‖F (mod4 q y)‖) * S.card +
        (q:ℝ)^4 * ((q:ℝ)^4 * (S.card * eps)) :=
      add_le_add (mul_le_mul_of_nonneg_right low (by positivity))
        (mul_le_mul_of_nonneg_right (card4 U) (by positivity))
    _ = _ := by
      rw [mul_assoc _ (_ + _) _, add_mul (_ / _) _ _, div_mul_cancel₀ _ hq.ne']
      dsimp [F]
      ring

end Cb

/-! ## Summing the remainders in blocks of moduli -/

namespace Cb
open Finset Filter

namespace Levels

/- A block U ≤ q ≤ tU of moduli. H bounds the four coordinates of every
retained Fourier frequency. -/
set_option maxHeartbeats 800000 in
lemma block_arith {t U Q H : ℝ} (ht : 1 ≤ t) (hu : 0 < U) (hu' : U ≤ t^1860)
    (hq : Q = t * U) (hh : 0 ≤ H) (hh' : H * t^969 ≤ U) :
    t^2 * ((t^5 * Q^2 * H^4 + t^4 * Q^3 * H^2) / U^4 + Q^5 * (1 / t^10240)) ≤ 3 / t^2 := by
  have ht' : 0 < t := by linarith
  subst Q
  have h₁ : t^11 * H^4 ≤ U^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < t^3876 by positivity)
    calc
      _ = t^11 * (H * t^969)^4 := by ring
      _ ≤ t^11 * U^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' _) (by positivity)
      _ = U^2 * (t^11 * U^2) := by ring
      _ ≤ U^2 * (t^11 * (t^1860)^2) := by gcongr
      _ = U^2 * t^3731 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by positivity)
  have h₂ : t^11 * H^2 ≤ U := by
    apply le_of_mul_le_mul_right _ (show 0 < t^1938 by positivity)
    calc
      _ = t^11 * (H * t^969)^2 := by ring
      _ ≤ t^11 * U^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' _) (by positivity)
      _ = U * (t^11 * U) := by ring
      _ ≤ U * (t^11 * t^1860) := by gcongr
      _ = U * t^1871 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) hu.le
  have h₃ : t^4 * (t*U)^5 ≤ t^10240 := calc
    _ ≤ t^4 * (t * t^1860)^5 := by gcongr
    _ = t^9309 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht (by decide)
  have h₄ : t^2 * (t^5 * (t*U)^2 * H^4 / U^4) ≤ 1 / t^2 := by
    field_simp
    exact h₁
  have h₅ : t^2 * (t^4 * (t*U)^3 * H^2 / U^4) ≤ 1 / t^2 := by
    field_simp
    exact h₂
  have h₆ : t^2 * ((t*U)^5 * (1 / t^10240)) ≤ 1 / t^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (t^4 * (t*U)^5) / t^10240 := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 h₃
  rw [add_div, mul_add, mul_add]
  exact (add_le_add (add_le_add h₄ h₅) h₆).trans_eq (by ring)

lemma freq_mono {a b : ℕ} (hab : a ≤ b) : freq a ⊆ freq b := by
  intro y hy
  simp only [freq, mem_erase, mem_product, mem_Icc] at hy ⊢
  exact ⟨hy.1, by omega⟩

variable (G : ℕ → ℤ × ℤ × ℤ × ℤ → ℝ)
variable {t : ℕ}

noncomputable def cost (t q : ℕ) : ℝ :=
  (q.divisors.card : ℝ)^2 *
    ((∑ y ∈ freq (q / t^970), G q y) / (q:ℝ)^4 + (q:ℝ)^4 * (1 / (t:ℝ)^10240))

set_option maxHeartbeats 1000000 in
lemma block_sum (hg : ∀ q y, 0 ≤ G q y) (ht : 1 < t)
    (hτ : ∀ n : ℕ, n ≤ t^1861 → n.divisors.card ≤ t)
    (he : ∀ (Q H : ℕ) (S : Finset ℕ), Q ≤ t^1861 → H ≤ t^900 →
      (∀ q ∈ S, q ≤ Q ∧ Squarefree q ∧ q.Coprime 6) →
      (∑ q ∈ S, ∑ y ∈ freq H, G q y) ≤
        (t:ℝ)^5 * (Q:ℝ)^2 * (H:ℝ)^4 + (t:ℝ)^4 * (Q:ℝ)^3 * (H:ℝ)^2)
    {U : ℕ} (hu : 0 < U) (hub : U ≤ t^1860) (S : Finset ℕ)
    (hs : ∀ q ∈ S, U ≤ q ∧ q ≤ t*U ∧ Squarefree q ∧ q.Coprime 6) :
    ∑ q ∈ S, cost G t q ≤ 3 / (t:ℝ)^2 := by
  let Q := t*U
  let H := Q / t^970
  have ht0 : 0 < t := by omega
  have hsucc (k l : ℕ) (e : l = k + 1) (h : U ≤ t^k) : Q ≤ t^l := by
    rw [e, pow_succ']
    exact Nat.mul_le_mul_left t h
  have hQ := hsucc 1860 1861 rfl hub
  have hHU : H * t^969 ≤ U := by
    apply Nat.le_of_mul_le_mul_left _ ht0
    rw [← mul_assoc, mul_comm t H, mul_assoc, ← pow_succ', show 969 + 1 = 970 from rfl]
    exact Nat.div_mul_le_self Q (t^970)
  have hH : H ≤ t^900 := by
    have aux (i j k : ℕ) (e : k ≤ i+j) (h : H * t^j ≤ U) (h' : U ≤ t^k) :
        H ≤ t^i := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos ht0 j)
      rw [← pow_add]
      exact h.trans (h'.trans (Nat.pow_le_pow_right ht0 e))
    exact aux 900 969 1860 (by decide) hHU hub
  have hS := he Q H S hQ hH (fun q hq => (hs q hq).2)
  have hcard : S.card ≤ Q := by
    have hsub : S ⊆ Icc 1 Q :=
      fun q hq => mem_Icc.mpr ⟨hu.trans_le (hs q hq).1, (hs q hq).2.1⟩
    simpa using card_le_card hsub
  calc
    _ ≤ ∑ q ∈ S, (t:ℝ)^2 * ((∑ y ∈ freq H, G q y) / (U:ℝ)^4 +
        (Q:ℝ)^4 * (1 / (t:ℝ)^10240)) := by
      refine sum_le_sum fun q hq => ?_
      have htau := hτ _ ((hs q hq).2.1.trans hQ)
      have hl := (hs q hq).1
      have hh : q ≤ Q := (hs q hq).2.1
      have hf := freq_mono (Nat.div_le_div_right hh (c := t^970))
      have hsum := sum_le_sum_of_subset_of_nonneg (f := G q) hf (fun y _ _ => hg q y)
      have hpos : 0 ≤ ∑ y ∈ freq (q / t^970), G q y := sum_nonneg fun y _ => hg q y
      have hpos' : 0 ≤ ∑ y ∈ freq H, G q y := sum_nonneg fun y _ => hg q y
      unfold cost
      gcongr
    _ ≤ (t:ℝ)^2 * (((t:ℝ)^5 * (Q:ℝ)^2 * (H:ℝ)^4 +
        (t:ℝ)^4 * (Q:ℝ)^3 * (H:ℝ)^2) / (U:ℝ)^4 + (Q:ℝ)^5 * (1 / (t:ℝ)^10240)) := by
      rw [← mul_sum, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine add_le_add (div_le_div_of_nonneg_right hS (by positivity)) ?_
      calc
        _ ≤ (Q:ℝ) * ((Q:ℝ)^4 * (1 / (t:ℝ)^10240)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := block_arith (by exact_mod_cast ht.le) (by positivity) (by exact_mod_cast hub)
      (by unfold Q; push_cast; rfl) (by positivity) (by exact_mod_cast hHU)

set_option maxHeartbeats 800000 in
theorem level_sum (hg : ∀ q y, 0 ≤ G q y)
    (hbound : ∀ᶠ t : ℕ in atTop, ∀ (Q H : ℕ) (S : Finset ℕ), Q ≤ t^1861 → H ≤ t^900 →
      (∀ q ∈ S, q ≤ Q ∧ Squarefree q ∧ q.Coprime 6) →
      (∑ q ∈ S, ∑ y ∈ freq H, G q y) ≤
        (t:ℝ)^5 * (Q:ℝ)^2 * (H:ℝ)^4 + (t:ℝ)^4 * (Q:ℝ)^3 * (H:ℝ)^2) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ q ∈ S, q ≤ t^1860 ∧ Squarefree q ∧ q.Coprime 6) →
      ∑ q ∈ S, cost G t q ≤ 1 / (t:ℝ) := by
  filter_upwards [eventually_ge_atTop 5583, small_tau 1861, hbound] with t ht hτ he S hs
  have ht' : 1 < t := by omega
  have hm : ∀ q ∈ S, Nat.log t q ∈ range 1861 := by
    intro q hq
    have hlog (k l : ℕ) (e : l = k + 1) (h : q ≤ t^k) : Nat.log t q ∈ range l := by
      rw [e, mem_range]
      exact Nat.lt_succ_of_le ((Nat.log_mono_right h).trans_eq (Nat.log_pow ht' k))
    exact hlog 1860 1861 rfl (hs q hq).1
  rw [← sum_fiberwise_of_maps_to (g := Nat.log t) hm]
  have hpow {k l : ℕ} (hk : k ∈ range (l+1)) : t^k ≤ t^l :=
    Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hk))
  calc
    _ ≤ ∑ _k ∈ range 1861, 3 / (t:ℝ)^2 := by
      refine sum_le_sum fun k hk => block_sum G hg ht' hτ he (U := t^k)
        (by positivity) (hpow (l := 1860) hk) _ ?_
      intro q hq
      obtain ⟨hqs, rfl⟩ := mem_filter.mp hq
      exact ⟨Nat.pow_log_le_self _ (hs q hqs).2.1.ne_zero,
        (Nat.lt_pow_succ_log_self ht' q).le.trans_eq (pow_succ' t _), (hs q hqs).2⟩
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have h : (5583:ℝ) ≤ t := by exact_mod_cast ht
      have htp : 0 < (t:ℝ) := by linarith
      push_cast
      field_simp
      linarith

end Levels
end Cb

/-! ## The uniform upper bound for one cube -/

namespace Cb
open Filter Finset Topology

/- Sieve after smoothing. The bound for the sum of all absolute remainders
is relative to the mass of the smoothed box, uniformly in its translate. -/
set_option maxHeartbeats 1200000 in
theorem smooth_sift : ∀ᶠ t : ℕ in atTop, ∀ u : ℤ × ℤ × ℤ × ℤ,
    let S := smooth u (t^984) 1024 (t^980)
    ((S.filter (fun w => (P (t^930)).Coprime (D (unsmooth w)).natAbs)).card : ℝ) ≤
      (S.card : ℝ) * (1 / (310 * Real.log t) + 1 / (t:ℝ)) := by
  have hn (q y) : 0 ≤ specNorm q y := by unfold specNorm; split <;> simp
  filter_upwards [eventually_gt_atTop 1, Levels.level_sum specNorm hn spectral_sum]
    with t ht hsum u
  let R := t^930
  have ht0 : 0 < t := by omega
  have hr : 1 < R := one_lt_pow₀ ht (by decide)
  let S := smooth u (t^984) 1024 (t^980)
  let M := (P R).divisors.filter (fun q => q ≤ R^2)
  have hM : ∀ q ∈ M, q ≤ t^1860 ∧ Squarefree q ∧ q.Coprime 6 := by
    intro q hq
    obtain ⟨hd, hq⟩ := mem_filter.mp hq
    have hd' := Nat.dvd_of_mem_divisors hd
    exact ⟨hq.trans_eq (by unfold R; rw [← pow_mul]), (P_squarefree R).squarefree_of_dvd hd',
      (P_coprime R).of_dvd_left hd'⟩
  refine (sieve_apply S (fun w => (D (unsmooth w)).natAbs) R hr).trans ?_
  change _ ≤ (S.card:ℝ) * _
  rw [mul_add]
  apply add_le_add
  · have hl : Real.log (R:ℝ) = 930 * Real.log t := by
      rw [show R = t^930 by rfl, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    rw [hl]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum M hM) (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨_, hs, hc⟩ := hM q hq
    have : NeZero q := ⟨hs.ne_zero⟩
    have hi := inversion_bound S unsmooth hs hc (q / t^970) (1 / (t:ℝ)^10240)
      (by positivity) (expo_decay t q ht.le u)
    have he (y) : specNorm q y = ‖spec4 q ZMod.stdAddChar (mod4 q y)‖ := by
      rw [specNorm, dif_neg hs.ne_zero]
    simp only [Levels.cost, he]
    rw [mul_left_comm (S.card:ℝ)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)

lemma box_factor : ∀ᶠ t : ℕ in atTop,
    ((t:ℝ)^984 + 1024 * (t:ℝ)^980)^4 * (1 / (310 * Real.log t) + 1 / (t:ℝ)) ≤
      ((t:ℝ)^984)^4 / (307 * Real.log t) := by
  have ha : Tendsto (fun t : ℕ => (1 + 1024 / (t:ℝ)^4)^4) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1024:ℝ)) |>.div_atTop
      ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).add h).pow 4
  have hb : Tendsto (fun t : ℕ => Real.log t / t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.isLittleO_pow_log_id_atTop
      (n := 1)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun t : ℕ => (1 + 1024 / (t:ℝ)^4)^4 * (1 / 310 + Real.log t / t))
      atTop (𝓝 (1 / 310)) := by
    simpa using ha.mul ((tendsto_const_nhds (x := (1/310:ℝ))).add hb)
  filter_upwards [eventually_gt_atTop 1, h.eventually (gt_mem_nhds (by norm_num :
    (1:ℝ) / 310 < 1 / 307))] with t ht he
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
  have hlog := Real.log_pos ht'
  have hX : 0 < (t:ℝ) := by linarith
  have hid : (t:ℝ)^984 + 1024 * (t:ℝ)^980 = (t:ℝ)^984 * (1 + 1024 / (t:ℝ)^4) := by
    field_simp
  rw [hid, mul_pow, mul_assoc, div_eq_mul_one_div (((t:ℝ)^984)^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_right _ hlog
  convert (le_of_lt he) using 1 <;> field_simp

theorem box_sift : ∀ᶠ t : ℕ in atTop, ∀ u : ℤ × ℤ × ℤ × ℤ,
    (((cube u (t^984)).filter (fun x => (P (t^930)).Coprime (D x).natAbs)).card : ℝ) ≤
      ((t:ℝ)^984)^4 / (307 * Real.log t) := by
  filter_upwards [smooth_sift, box_factor, eventually_gt_atTop 1] with t hs hf ht u
  have hp := noise_pos 1024 (t^980) (pow_pos (by omega) _)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  have h := smooth_cover u (t^984) 1024 (t^980)
    (fun x => (P (t^930)).Coprime (D x).natAbs)
  rw [← Nat.cast_mul]
  refine ((Nat.cast_le.mpr h).trans (hs u)).trans ?_
  rw [smooth_card, Nat.cast_mul, mul_right_comm _ ((noise _ _).card:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast
  exact hf

end Cb

/-! ## Recovering every integer endpoint -/

namespace Cb
open Filter Topology

/- Interpolate over adjacent integer powers. No monotonicity of f is required. -/
theorem interpolate (f : ℕ → ℝ)
    (hf : ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, 12 * N ≤ t^4000 →
      f N ≤ (t : ℝ)^4000 / (635000 * Real.log t)) :
    ∀ᶠ N : ℕ in atTop, f N ≤ (N : ℝ) / (13 * Real.log N) := by
  have ratio (k : ℕ) : ∀ᶠ u : ℕ in atTop,
      ((u : ℝ) + 1)^k ≤ 101 / 100 * (u : ℝ)^k := by
    have h : Tendsto (fun u : ℕ => (1 + (u : ℝ)⁻¹)^k) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat).pow k
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 101/100)),
      eventually_gt_atTop 0] with u hu hpos
    have hs : (u : ℝ) + 1 = (1 + (u : ℝ)⁻¹) * u := by
      rw [add_mul, one_mul, inv_mul_cancel₀ (by positivity)]
    rw [hs, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_of_lt hu) (by positivity)
  have hk : (4000:ℕ) ≠ 0 := by decide
  generalize he : (4000:ℕ) = k at hf hk
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.and (ratio k))
  filter_upwards [eventually_gt_atTop ((M+1)^k), eventually_gt_atTop 1] with N hn hn1
  have hex : ∃ t : ℕ, 12 * N ≤ t^k := ⟨12*N, Nat.le_self_pow hk _⟩
  let t := Nat.find hex
  have ht : 12 * N ≤ t^k := Nat.find_spec hex
  have htM : M + 1 < t := by
    by_contra! h
    exact (not_lt_of_ge (ht.trans (Nat.pow_le_pow_left h k))) (by omega)
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hprev : u^k < 12*N := lt_of_not_ge (Nat.find_min hex (show u < t by omega))
  have hup : (t : ℝ)^k ≤ 101 / 100 * (12 * (N:ℝ)) := by
    rw [hu, Nat.cast_succ]
    exact (hM u (by omega)).2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hprev.le) (by norm_num))
  have hnlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn1)
  have htlog := Real.log_pos (show (1:ℝ) < t by exact_mod_cast (show 1 < t by omega))
  have hlog : Real.log N ≤ 4000 * Real.log t := by
    have hnt : (N : ℝ) ≤ (t : ℝ)^k := by exact_mod_cast (show N ≤ t^k by omega)
    simpa only [Real.log_pow, ← he, Nat.cast_ofNat] using Real.log_le_log (by positivity) hnt
  refine ((hM t (by omega)).1 N ht).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 101 / 100 * (12 * (N:ℝ)) * (13 * (4000 * Real.log t)) :=
      mul_le_mul hup (mul_le_mul_of_nonneg_left hlog (by norm_num))
        (by positivity) (by positivity)
    _ ≤ (N:ℝ) * (635000 * Real.log t) := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) htlog.le]

end Cb

/-! ## Counting distinct prime discriminant quotients -/

namespace Cb
open Finset Filter

/- Count in whole 432L-cubes meeting the part away from the cusp.
Every such real cube lies inside the enlarged body. -/
set_option maxHeartbeats 1000000 in
theorem bulk_count : ∀ᶠ t : ℕ in atTop, ∀ S : Finset (ℤ × ℤ × ℤ × ℤ),
    (∀ x ∈ S, red x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ 0 < D x ∧ D x ≤ (t:ℤ)^4000 ∧
      (t:ℤ)^999 < x.1 ∧ D x % 432 = 348 ∧ (P (t^930)).Coprime (D x).natAbs) →
    (S.card:ℝ) ≤ (t:ℝ)^4000 / (645000 * Real.log t) := by
  filter_upwards [eventually_gt_atTop 1, bulk_stable, box_sift] with t ht hst hbox S hs
  let V := (153 / 1000 : ℝ) * (1001/1000 * (t:ℝ)^4000)
  let B := (432:ℝ)^4 / 324 * (((t:ℝ)^984)^4 / (307 * Real.log t))
  have ht0 : 0 < t := by omega
  have hl := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hcard : (S.card:ℝ) * ((↑(432*t^984 : ℕ) : ℝ)^4) ≤ V * B := by
    refine grid_count S (432*t^984) (by positivity) V B
      (by unfold V; positivity) (by unfold B; positivity) _
      (body_volume (X := 1001/1000 * (t:ℝ)^4000) (by positivity)) ?_ ?_
    · intro x hx w y z r hw hy hz hr
      obtain ⟨hred,hpos,hd,ha,_⟩ := hs x hx
      push_cast at hw hy hz hr
      exact hst _ _ _ _ hred hpos hd ha w y z r hw hy hz hr
    intro u
    refine le_trans ?_ (local_transfer (P (t^930)) (t^984) (P_coprime _) _ hbox u)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hx₂, (hs x hx₁).2.2.2.2⟩
  apply le_of_mul_le_mul_right _ (show 0 < (↑(432*t^984 : ℕ) : ℝ)^4 by positivity)
  refine hcard.trans ?_
  unfold V B
  push_cast
  field_simp
  norm_num

lemma prime_passes {p R : ℕ} (hp : p.Prime) (h : R < p) : (P R).Coprime (12 * p) := by
  have hx : (P R).Coprime 12 := ((P_coprime R).pow_right 2).of_dvd_right (by decide)
  exact hx.mul_right (hp.coprime_iff_not_dvd.mpr
    (fun hd => h.not_ge (P_prime_bound hp hd).2)).symm

lemma room : ∀ᶠ t : ℕ in atTop,
    (t:ℝ)^930 + ((t:ℝ)^4000 / (Real.log t)^2 + (t:ℝ)^4000 / (645000 * Real.log t)) ≤
      (t:ℝ)^4000 / (635000 * Real.log t) := by
  filter_upwards [eventually_gt_atTop 1, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (10^8:ℝ))]
    with t ht hl
  change (10:ℝ)^8 ≤ Real.log t at hl
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
  have hpos := Real.log_pos ht'
  have hl' : Real.log t ≤ t := Real.log_le_self (by linarith)
  have h : (t:ℝ)^930 ≤ (t:ℝ)^4000 / (Real.log t)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (t:ℝ)^930 * (t:ℝ)^2 := by gcongr
      _ = (t:ℝ)^932 := (pow_add _ 930 2).symm
      _ ≤ _ := pow_le_pow_right₀ ht'.le (by decide)
  refine (add_le_add h le_rfl).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (t:ℝ)^4000 by positivity), hl,
    show 0 ≤ (t:ℝ)^4000 by positivity]

/- Choose one reduced representative for each prime. Equality of two
representatives forces equality of the primes by their discriminants. -/
set_option maxHeartbeats 1000000 in
theorem count_reduced : ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p % 36 = 29 ∧ 12 * p ≤ t^4000 ∧
      ∃ x : ℤ × ℤ × ℤ × ℤ, red x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ D x = 12 * (p:ℤ)) →
    (S.card:ℝ) ≤ (t:ℝ)^4000 / (635000 * Real.log t) := by
  classical
  filter_upwards [room, cusp_count, bulk_count] with t hr hc hb S hs
  let A := S.filter (fun p => p ≤ t^930)
  let E := S.filter (fun p => ¬ p ≤ t^930)
  have ha : A.card ≤ t^930 := by
    have hsub : A ⊆ Icc 1 (t^930) := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hs _ h1).1.one_le,h2⟩
    simpa using card_le_card hsub
  choose! F hF using (fun p hp => (hs p hp).2.2.2)
  let T := E.image F
  have heq : T.card = E.card := by
    apply card_image_of_injOn
    intro p hp q hq hpq
    have hd := (hF p (mem_filter.mp hp).1).2
    rw [hpq, (hF q (mem_filter.mp hq).1).2] at hd
    omega
  have hT (x) (hx : x ∈ T) : red x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ 0 < D x ∧
      D x ≤ (t:ℤ)^4000 ∧ D x % 432 = 348 ∧ (P (t^930)).Coprime (D x).natAbs := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hpr,hmod,hsize,_⟩ := hs p h1
    obtain ⟨hred,hD⟩ := hF p h1
    rw [hD]
    have hpos := hpr.pos
    refine ⟨hred, by omega, by exact_mod_cast hsize, by omega, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact prime_passes hpr (not_le.mp h2)
  have hcard : S.card = A.card + T.card := by
    rw [heq]
    exact (card_filter_add_card_filter_not (s := S) (fun p => p ≤ t^930)).symm
  rw [hcard, Nat.cast_add]
  refine le_trans (add_le_add (by exact_mod_cast ha : (A.card:ℝ) ≤ (t:ℝ)^930) ?_) hr
  rw [← card_filter_add_card_filter_not (s := T) (p := fun x => x.1 ≤ (t:ℤ)^999),
    Nat.cast_add]
  apply add_le_add
  · apply hc
    intro x hx
    obtain ⟨hm,ha'⟩ := mem_filter.mp hx
    obtain ⟨hred,hpos,hb',_⟩ := hT x hm
    exact ⟨hred,hpos,hb',ha'⟩
  · apply hb
    intro x hx
    obtain ⟨hm,ha'⟩ := mem_filter.mp hx
    obtain ⟨hred,hpos,hb',hpass⟩ := hT x hm
    exact ⟨hred,hpos,hb',not_le.mp ha',hpass⟩

end Cb

theorem OMA.solution : OMA.R_oeis_a161682_R1.H1 := by
  classical
  unfold OMA.R_oeis_a161682_R1.H1
  apply Cb.interpolate
  filter_upwards [Cb.count_reduced] with t h N hN
  apply h
  intro p hp
  change p ∈ (Finset.range (N+1)).filter (fun r : ℕ => r.Prime ∧ r % 36 = 29 ∧
    ∃ a b c d : ℤ, a ≠ 0 ∧ Cb.disc a b c d = 12 * (r:ℤ) ∧
      ∀ z : ℚ, (a:ℚ)*z^3 + (b:ℚ)*z^2 + (c:ℚ)*z + (d:ℚ) ≠ 0) at hp
  obtain ⟨hpN,hp,hmod,a,b,c,d,ha,hd,hir⟩ := Finset.mem_filter.mp hp
  have hle := Finset.mem_range.mp hpN
  have hpos : 0 < Cb.disc a b c d := by rw [hd]; have := hp.pos; positivity
  obtain ⟨w,x,y,z,hr,he⟩ := Cb.reduce_form ha hpos hir
  exact ⟨hp,hmod,by omega,(w,x,y,z),hr,he.trans hd⟩
