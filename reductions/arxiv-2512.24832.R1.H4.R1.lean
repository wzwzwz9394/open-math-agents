import OMAReductions.R_arxiv_2512_24832_R1

open Filter Set Real OMA.S_arxiv_2512_24832
open scoped Topology

namespace OMA.R_arxiv_2512_24832_R1_H4_R1

/-- The full layers of the order-seven triangular tiling give the
vertex and edge counts of Proposition 2.4 of Sagmeister and Swanepoel. -/
def H1 : Prop := ∀ k : ℕ,
  (7 : ℝ) * (3 * (Nat.fib (2*k+1) : ℝ) - Nat.fib (2*k) - 3) ≤
    maxContacts orderSevenDiameter (7 * Nat.fib (2*k+1) - 6)

/-- The remaining small-diameter regime of the strict extremality conjecture. -/
def H2 : Prop := ∀ d : ℝ, 0 < d → d < 547858/1000000 →
  contactDensity d < (7 - sqrt 5) / 2

/-- Below the order-seven diameter, outside the triangle-square exception,
the area and generic face-charge bounds share a boundary length b. -/
def H3 : Prop := ∀ d : ℝ, 2/3 < d → d < orderSevenDiameter →
    (d < 76217/100000 ∨ 76218/100000 < d) → ∀ n : ℕ, 0 < n →
    let u := arctan (sqrt ((cosh d - 1) / 2))
    maxContacts d n ≤ n ∨ ∃ b : ℕ,
      0 ≤ 2*(n : ℝ)-2-b ∧
      (π - 3 * arccos (cosh d / (1 + cosh d))) * (2*(n : ℝ)-2-b) ≤ b * (2*u) ∧
      3*(maxContacts d n : ℝ)+2*b+9 ≤ 8*n

/-- The universal upper bound in Proposition 6.1, restricted to
order-seven and larger diameters. -/
def H4 : Prop := ∀ d : ℝ, orderSevenDiameter ≤ d → ∀ n : ℕ, 0 < n →
  let x := π / arccos (cosh d / (1 + cosh d))
  (maxContacts d n : ℝ) ≤ (x - sqrt ((x - 1) * (x - 3))) * n

theorem order_seven_cosh : cosh orderSevenDiameter = cos (2*π/7) / (1 - cos (2*π/7)) ∧
    0 < orderSevenDiameter := by
  let t := 2 * π / 7
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < π / 3 := by dsimp [t]; linarith [pi_pos]
  have htπ : t ≤ π := by linarith [pi_pos]
  have h₂ : 1 / 2 < cos t := by
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos ⟨ht.le, htπ⟩ ⟨by positivity, by linarith [pi_pos]⟩ ht'
  have h₁ : cos t < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨ht.le, htπ⟩ ht
  have hd : 1 < cos t / (1 - cos t) :=
    (lt_div_iff₀ (sub_pos.mpr h₁)).2 (by linarith)
  change cosh (arcosh (cos t / (1 - cos t))) = _ ∧ 0 < arcosh (cos t / (1 - cos t))
  exact ⟨cosh_arcosh hd.le,
    (arcosh_nonneg hd.le).lt_of_ne (fun h => hd.ne' ((arcosh_eq_zero_iff hd.le).mp h.symm))⟩

private theorem diameter_angle :
    arccos (cosh orderSevenDiameter / (1 + cosh orderSevenDiameter)) = 2 * π / 7 := by
  let t := 2 * π / 7
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t ≤ π := by dsimp [t]; linarith [pi_pos]
  have hc : cos t < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨ht.le, htπ⟩ ht
  have hsum : 1 + cos t / (1 - cos t) = 1 / (1 - cos t) := by
    field_simp [(sub_pos.mpr hc).ne']
    ring
  rw [order_seven_cosh.1]
  change arccos ((cos t / (1 - cos t)) / (1 + cos t / (1 - cos t))) = t
  rw [hsum, show (cos t / (1 - cos t)) / (1 / (1 - cos t)) = cos t by
    field_simp [(sub_pos.mpr hc).ne'], arccos_cos ht.le htπ]

private theorem universal_ratio_gt {d : ℝ} (hd : orderSevenDiameter < d) :
    (7/2 : ℝ) < π / arccos (cosh d / (1 + cosh d)) := by
  have hcosh : cosh orderSevenDiameter < cosh d :=
    cosh_strictMonoOn (show orderSevenDiameter ∈ Ici 0 from order_seven_cosh.2.le)
      (show d ∈ Ici 0 from order_seven_cosh.2.le.trans hd.le) hd
  have hfrac : cosh orderSevenDiameter / (1 + cosh orderSevenDiameter) <
      cosh d / (1 + cosh d) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hcosh]
  have harg {z : ℝ} : cosh z / (1 + cosh z) ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)
    · exact (div_le_one (by positivity)).2 (by linarith)
  have ha : arccos (cosh d / (1 + cosh d)) < 2 * π / 7 := by
    rw [← diameter_angle]
    exact strictAntiOn_arccos harg harg hfrac
  have ha₀ : 0 < arccos (cosh d / (1 + cosh d)) :=
    arccos_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))
  exact (lt_div_iff₀ ha₀).2 (by linarith)

private theorem universal_cap_lt {x : ℝ} (hx : 7/2 < x) :
    x - sqrt ((x - 1)*(x - 3)) < (7 - sqrt 5)/2 := by
  have hrad : 0 ≤ (x - 1)*(x - 3) := mul_nonneg (by linarith) (by linarith)
  have hs : sqrt (5:ℝ)^2 = 5 := sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ sqrt (5:ℝ) := sqrt_nonneg _
  have hs₃ : sqrt (5:ℝ) < 3 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hprod := mul_pos (sub_pos.mpr hx) (show 0 < 3 - sqrt (5:ℝ) by linarith)
  have hsq : (x - (7 - sqrt 5)/2)^2 < (sqrt ((x-1)*(x-3)))^2 := by
    rw [sq_sqrt hrad]
    nlinarith only [hs, hprod]
  exact sub_lt_comm.mp ((sq_lt_sq₀ (by linarith) (sqrt_nonneg _)).mp hsq)

private theorem order_seven_density (hlayers : H1) (hupper : H4) :
    (7 - sqrt 5) / 2 ≤ contactDensity orderSevenDiameter := by
  let f := fun k : ℕ => Nat.fib (2*k+1)
  let g := fun k : ℕ => Nat.fib (2*k)
  have hf (k : ℕ) : 0 < f k := Nat.fib_pos.2 (by omega)
  have hn (k : ℕ) : 0 < 7*f k-6 := by have := hf k; omega
  have hcasts (k : ℕ) : ((7*f k-6 : ℕ) : ℝ) = 7*(f k : ℝ)-6 := by
    rw [Nat.cast_sub (by have := hf k; omega), Nat.cast_mul]
    norm_num
  let rates : Set ℝ := {r | ∃ n : ℕ, 0 < n ∧ r = (maxContacts orderSevenDiameter n : ℝ)/n}
  have hb : BddAbove rates := by
    use (7/2 : ℝ)
    rintro _ ⟨n, hn, rfl⟩
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := hupper orderSevenDiameter le_rfl n hn
    dsimp only at h
    rw [diameter_angle, show π / (2*π/7) = (7/2 : ℝ) by field_simp [pi_ne_zero]] at h
    apply (div_le_iff₀ hp).2 (h.trans _)
    exact mul_le_mul_of_nonneg_right (by linarith [sqrt_nonneg (((7/2 : ℝ)-1)*((7/2 : ℝ)-3))]) hp.le
  have hbound (k : ℕ) :
      7*(3 - (g k : ℝ)/(f k : ℝ) - 3/(f k : ℝ))/(7 - 6/(f k : ℝ)) ≤
        contactDensity orderSevenDiameter := by
    have hpf : (0:ℝ) < f k := by exact_mod_cast hf k
    have hpn : (0:ℝ) < (7*f k-6 : ℕ) := by exact_mod_cast hn k
    have hden : 0 < 7 - 6/(f k : ℝ) := by
      have hd : 0 < 7*(f k : ℝ) - 6 := by rwa [hcasts] at hpn
      linarith [(div_lt_iff₀ hpf).2 (show (6:ℝ) < 7*(f k : ℝ) by linarith)]
    have hrewrite : 7*(3 - (g k : ℝ)/(f k : ℝ) - 3/(f k : ℝ))/(7 - 6/(f k : ℝ)) =
        7*(3*(f k : ℝ)-(g k : ℝ)-3)/((7*f k-6 : ℕ) : ℝ) := by
      have hd : 7*(f k : ℝ)-6 ≠ 0 := by rw [← hcasts]; exact hpn.ne'
      rw [hcasts]
      field_simp [hpf.ne', hden.ne', hd]
    rw [hrewrite]
    refine (div_le_div_of_nonneg_right (hlayers k) hpn.le).trans (le_csSup hb ?_)
    exact ⟨_, hn k, rfl⟩
  have hfTop : Tendsto f atTop atTop := tendsto_atTop_atTop.2 fun b => by
    refine ⟨b+5, fun k hk => ?_⟩
    exact (show b ≤ 2*k+1 by omega).trans (Nat.le_fib_self (by omega))
  have htwo : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  have hratio : Tendsto (fun k => (g k : ℝ)/(f k : ℝ)) atTop (𝓝 (-goldenConj)) :=
    tendsto_fib_div_fib_succ_atTop.comp htwo
  have hfinv : Tendsto (fun k => (f k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hfTop)
  have hlim := (((hratio.const_sub 3).sub (hfinv.const_mul 3)).const_mul 7).div
    ((hfinv.const_mul 6).const_sub 7) (by norm_num)
  have hlim' : Tendsto
      (fun k => 7*(3 - (g k : ℝ)/(f k : ℝ) - 3/(f k : ℝ))/(7 - 6/(f k : ℝ)))
        atTop (𝓝 ((7 - sqrt 5)/2)) := by
    convert hlim using 1
    · ext k
      change 7*(3 - (g k : ℝ)/(f k : ℝ) - 3/(f k : ℝ))/(7 - 6/(f k : ℝ)) =
        7*(3 - (g k : ℝ)/(f k : ℝ) - 3*(f k : ℝ)⁻¹)/(7 - 6*(f k : ℝ)⁻¹)
      simp only [div_eq_mul_inv]
    · congr 1
      dsimp only [goldenConj]
      ring
  exact le_of_tendsto hlim' (Eventually.of_forall hbound)

private theorem angle_defect_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ => π - 6 * arcsin (cos t / 2))
      (6 * (sin u / sqrt (3 + sin u ^ 2))) u := by
  have hc₀ := neg_one_le_cos u
  have hc₁ := cos_le_one u
  have h := (hasDerivAt_arcsin (x := cos u / 2) (by linarith) (by linarith)).comp u
    ((hasDerivAt_cos u).div_const 2)
  have hd := (h.const_mul 6).const_sub π
  have hs : 1 - (cos u / 2)^2 = (3 + sin u ^ 2)/4 := by
    nlinarith only [sin_sq_add_cos_sq u]
  have hderiv : -(6 * (1 / sqrt (1 - (cos u / 2)^2) * (-sin u / 2))) =
      6 * (sin u / sqrt (3 + sin u ^ 2)) := by
    rw [hs, sqrt_div (by positivity), show sqrt (4:ℝ) = 2 by norm_num]
    have hz : 0 < sqrt (3 + sin u ^ 2) := sqrt_pos.2 (by positivity)
    field_simp
  rw [← hderiv]
  exact hd

private theorem normalized_mono :
    MonotoneOn (fun x : ℝ => x / sqrt (3 + x^2)) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x / sqrt (3+x^2) ≤ y / sqrt (3+y^2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [(sq_le_sq₀ hx hy).2 hxy]

private theorem angle_defect_convex :
    ConvexOn ℝ (Icc 0 (π/2)) (fun u => π - 6 * arcsin (cos u / 2)) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · fun_prop
  · exact fun u _ => (angle_defect_deriv u).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [hx'.2, pi_pos])
    have hsy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy'.1 (by linarith [hy'.2, pi_pos])
    have hsin : sin x ≤ sin y := strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx'.1, pi_pos], hx'.2⟩ ⟨by linarith [hy'.1, pi_pos], hy'.2⟩ hxy
    rw [(angle_defect_deriv x).deriv, (angle_defect_deriv y).deriv]
    exact mul_le_mul_of_nonneg_left (normalized_mono hsx hsy hsin) (by norm_num)

private theorem angle_defect_at_eight_twenty_fifths :
    34*(2*(8/25 : ℝ)) ≤ 125*(π - 6*arcsin (cos (8/25) / 2)) := by
  let z : ℝ := 272/9375
  have hz₀ : 0 ≤ z := by norm_num [z]
  have hz := sin_le hz₀
  have hsqrt : sqrt (3:ℝ) ≤ 26/15 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs₀ : 0 ≤ sqrt (3:ℝ) := sqrt_nonneg _
  have hc := one_sub_sq_div_two_le_cos (x := z)
  have hhalf : 0 ≤ (4/25 : ℝ) - (4/25)^3/6 := by norm_num
  have hcos : cos (8/25 : ℝ) ≤ 1-2*((4/25 : ℝ) - (4/25)^3/6)^2 := by
    rw [show (8/25 : ℝ) = 2*(4/25) by norm_num, cos_two_mul_eq_one_sub]
    have hsin := sin_ge_sub_cube (x := (4/25 : ℝ)) (by norm_num)
    nlinarith only [(sq_le_sq₀ hhalf (hhalf.trans hsin)).2 hsin]
  have h : cos (8/25 : ℝ) / 2 ≤ sin (π/6 - z) := by
    rw [sin_sub, sin_pi_div_six, cos_pi_div_six]
    have hm := (mul_le_mul_of_nonneg_left hz hs₀).trans (mul_le_mul_of_nonneg_right hsqrt hz₀)
    dsimp [z] at hc hm
    linarith only [hcos, hc, hm]
  have hp := pi_gt_three
  have ha := (arcsin_le_iff_le_sin
    (show cos (8/25 : ℝ)/2 ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [neg_one_le_cos (8/25 : ℝ)], by linarith [cos_le_one (8/25 : ℝ)]⟩)
    (show π/6 - z ∈ Icc (-(π/2)) (π/2) from by
      constructor <;> dsimp [z] <;> linarith)).2 h
  dsimp [z] at ha
  linarith

private theorem triangle_angle (d : ℝ) :
    let u := arctan (sqrt ((cosh d - 1)/2))
    arccos (cosh d / (1 + cosh d)) = 2*arcsin (cos u / 2) := by
  let u := arctan (sqrt ((cosh d - 1)/2))
  have hq : 0 ≤ (cosh d - 1)/2 := by linarith [one_le_cosh d]
  have hc : cos u ^ 2 = 2 / (1 + cosh d) := by
    dsimp [u]
    rw [cos_sq_arctan, sq_sqrt hq, show 1 + (cosh d - 1)/2 = (1 + cosh d)/2 by ring,
      one_div_div]
  have harg₀ : 0 ≤ cos u / 2 := by
    have : 0 < cos u := cos_arctan_pos _
    positivity
  have harg₁ : cos u / 2 ≤ 1 := by linarith [cos_le_one u]
  have hθ₀ : 0 ≤ 2 * arcsin (cos u / 2) := by
    linarith [arcsin_nonneg.mpr harg₀]
  have hθπ : 2 * arcsin (cos u / 2) ≤ π := by linarith [arcsin_le_pi_div_two (cos u / 2)]
  have hcos : cos (2 * arcsin (cos u / 2)) = cosh d / (1+cosh d) := by
    rw [cos_two_mul_eq_one_sub, sin_arcsin (by linarith) harg₁, div_pow, hc]
    have hn : 1 + cosh d ≠ 0 := by positivity
    field_simp
    ring
  change arccos (cosh d / (1 + cosh d)) = _
  rw [← hcos, arccos_cos hθ₀ hθπ]

private theorem generic_ratio {d : ℝ} (hd : (2/3 : ℝ) < d) :
    let u := arctan (sqrt ((cosh d - 1) / 2))
    0 < 2*u ∧ 34*(2*u) ≤ 125*(π - 3*arccos (cosh d / (1 + cosh d))) := by
  let u := arctan (sqrt ((cosh d - 1) / 2))
  have hsinh : 0 ≤ sinh (d/2) := sinh_nonneg_iff.2 (by linarith)
  have hcosh : 0 < cosh (d/2) := cosh_pos _
  have hsq : (cosh d - 1)/2 = sinh (d/2)^2 := by
    rw [show cosh d = cosh (2*(d/2)) from congrArg cosh (by ring), cosh_two_mul]
    nlinarith only [cosh_sq_sub_sinh_sq (d/2)]
  have hcos : cos u = 1 / cosh (d/2) := by
    dsimp [u]
    rw [hsq, sqrt_sq hsinh, cos_arctan,
      show 1 + sinh (d/2)^2 = cosh (d/2)^2 by linarith [cosh_sq_sub_sinh_sq (d/2)],
      sqrt_sq hcosh.le]
  have hcosh' : (19/18 : ℝ) ≤ cosh (d/2) := by
    have hs : (1/6 : ℝ) ≤ sinh (d/4) :=
      (show (1/6 : ℝ) ≤ d/4 by linarith).trans (self_le_sinh_iff.2 (by linarith))
    have hs' := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/6) (by linarith)).2 hs
    rw [show d/2 = 2*(d/4) by ring, cosh_two_mul]
    nlinarith only [hs', cosh_sq_sub_sinh_sq (d/4)]
  have hul : (8/25 : ℝ) ≤ u := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 19/18) hcosh'
    have hc : cos u ≤ cos (8/25 : ℝ) := by
      rw [hcos]
      exact h.trans (by linarith [one_sub_sq_div_two_le_cos (x := (8/25 : ℝ))])
    exact strictAntiOn_cos.le_iff_ge
        ⟨arctan_nonneg.2 (sqrt_nonneg _), (arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])⟩
        ⟨by norm_num, by linarith [pi_gt_three]⟩ |>.mp hc
  have hu₀ : 0 < u := (by norm_num : (0:ℝ) < 8/25).trans_le hul
  have huπ : u ≤ π/2 := (arctan_lt_pi_div_two _).le
  have hslope := angle_defect_convex.monotoneOn_slope_gt
    (x := 0) ⟨le_rfl, by positivity⟩
    (show (8/25 : ℝ) ∈ {y ∈ Icc (0:ℝ) (π/2) | 0 < y} from
      ⟨⟨by norm_num, hul.trans huπ⟩, by norm_num⟩)
    (show u ∈ {y ∈ Icc (0:ℝ) (π/2) | 0 < y} from ⟨⟨hu₀.le, huπ⟩, hu₀⟩) hul
  have hzero : π - 6*arcsin (cos 0 / 2) = 0 := by
    rw [cos_zero, ← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  simp only [slope_def_field, sub_zero, hzero] at hslope
  have hbase := (le_div_iff₀ (by norm_num : (0:ℝ) < 8/25)).2
    (show (68/125 : ℝ)*(8/25) ≤ π - 6*arcsin (cos (8/25)/2) by
      linarith only [angle_defect_at_eight_twenty_fifths])
  have hfinal := (le_div_iff₀ hu₀).1 (hbase.trans hslope)
  change 0 < 2*u ∧ 34*(2*u) ≤ 125*(π - 3*arccos (cosh d / (1 + cosh d)))
  rw [triangle_angle d]
  exact ⟨by positivity, by linarith only [hfinal]⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2512_24832_R1.H4 := by
  intro hlayers hsmall hmedium hlarge
  have hseven := order_seven_density hlayers hlarge
  have hsqrt : sqrt (5:ℝ) ≤ 1118034/500000 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨by linarith, ?_⟩
  intro d hd hne hband hexcept
  rcases hband with h | h
  · exact (hsmall d hd h).trans_le hseven
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (lt_of_le_of_lt (OMA.R_arxiv_2512_24832_R1.density_cap d (1136/477) ?_) ?_).trans_le hseven
    · intro n hn
      rcases hmedium d h hlt hexcept n hn with hs | ⟨b, hcount, harea, hcharge⟩
      · have hs' : (maxContacts d n : ℝ) ≤ n := by exact_mod_cast hs
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · obtain ⟨hp, hr⟩ := generic_ratio h
        exact OMA.R_arxiv_2512_24832_R1.generic_charge hp hcount hr harea le_rfl hcharge
    · linarith
  · refine (lt_of_le_of_lt (OMA.R_arxiv_2512_24832_R1.density_cap d _ (hlarge d hgt.le))
      (universal_cap_lt (universal_ratio_gt hgt))).trans_le hseven

end OMA.R_arxiv_2512_24832_R1_H4_R1
