import OMAReductions.R_arxiv_2606_27606_R1_H3_R1_H2_R1

-- Step arxiv-2606.27606.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2606.27606.R1.H3.R1.H2.R1
-- Credit: @flash631

-- The two kernels after dividing the indices by the row index.
section

open Finset

namespace PengRow

noncomputable section

def r (t : ℝ) : ℝ := 1 / t ^ (2/3 : ℝ)

def k (t : ℝ) : ℝ :=
  (2 - 1 / (1+t) ^ (5/3 : ℝ) - (max (1-t) 0) ^ (4/3 : ℝ)) / (2*t)

def m (t : ℝ) : ℝ := k (1/t) * r t + k t - r (1+t) - r |1-t|

def F (t : ℝ) : ℝ := k t * r t + r t * m t

def G (t : ℝ) : ℝ := k t * r t + m t

end

end PengRow

end

section

namespace PengRow

lemma root_three {t : ℝ} (ht : 0 ≤ t) : (t ^ (1/3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_mul_natCast ht, show (1/3 : ℝ) * (↑(3:ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

lemma split_five {t : ℝ} (ht : 0 < t) :
    t ^ (5/3 : ℝ) = t ^ (2/3 : ℝ) * t := by
  rw [show (5/3 : ℝ) = 2/3 + 1 by norm_num, Real.rpow_add_one ht.ne']

lemma split_four {t : ℝ} (ht : 0 < t) :
    t ^ (4/3 : ℝ) = t^2 * r t := by
  rw [show (4/3 : ℝ) = 2 - 2/3 by norm_num, Real.rpow_sub ht, Real.rpow_ofNat, r]
  ring

lemma kflip_small {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    k (1/t) * r t = t^(1/3 : ℝ) - t^2 * r (1+t) / (2*(1+t)) := by
  have hu' : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using hu)
  have he : 1 + 1/t = (1+t)/t := by field_simp; ring
  have hr : t ^ (2/3 : ℝ) * t ^ (1/3 : ℝ) = t := by
    rw [← Real.rpow_add ht, show (2/3 : ℝ) + 1/3 = 1 by norm_num, Real.rpow_one]
  have hd : 0 < 1+t := by positivity
  rw [k, max_eq_right (sub_nonpos.mpr hu'), Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0),
    he, Real.div_rpow hd.le ht.le, split_five hd, split_five ht, r, r]
  have hh := (eq_div_iff (by positivity : t^(2/3 : ℝ) ≠ 0)).mpr
    (show t^(1/3 : ℝ) * t^(2/3 : ℝ) = t by rw [mul_comm, hr])
  rw [hh]
  field_simp
  ring

lemma W_identity {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    -m t + t^(1/3 : ℝ) =
      t + r (1+t) / 2 + (1 + t^2) * (r (1-t) + r (1+t) - 2)/(2*t) := by
  have hd : 0 < 1 + t := by positivity
  have hc : 0 < 1 - t := sub_pos.mpr hu
  rw [m, kflip_small ht hu.le, abs_of_pos hc, k, max_eq_left hc.le, split_four hc,
    split_five hd, show r (1+t) = 1 / (1+t) ^ (2/3 : ℝ) from rfl]
  field_simp
  ring

end PengRow

end

section

open Finset MeasureTheory

namespace PengRow

noncomputable section

def U (t : ℝ) : ℝ := r (1+t)
def V (t : ℝ) : ℝ := r |1-t|
def L (t : ℝ) : ℝ := r t * U t
def R (t : ℝ) : ℝ := r t * V t
def P (t : ℝ) : ℝ := r t ^ 2 * k (1/t)
def Q (t : ℝ) : ℝ := k t * r t
def g (t : ℝ) : ℝ := k (1/t) * r t
def err (i N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (i : ℝ) * (∫ t in (0 : ℝ)..((N : ℝ)/i), f t) -
    ∑ j ∈ Icc 1 N, f ((j : ℝ)/i)

end

end PengRow

end

-- Polynomial lower bounds for the reflected kernels.
section

namespace PengRow

/-- Comparing with (1+t)^(-2/3) using a first order differential inequality. -/
lemma compareP (P : ℝ → ℝ) (h0 : P 0 = 1)
    (h : ∀ x : ℝ, -1 < x → ∃ b : ℝ, HasDerivAt P b x ∧
      (3*(1+x)*b+2*P x)*x ≤ 0)
    (t : ℝ) (ht : -1 < t) : P t ≤ r (1+t) := by
  let f (x : ℝ) := P x * (1+x)^(2/3 : ℝ)
  have hf (x : ℝ) (hx : -1 < x) :
      DifferentiableAt ℝ f x ∧ deriv f x * x ≤ 0 := by
    obtain ⟨b,db,hb⟩ := h x hx
    have hp : 0 < 1+x := by linarith
    have dp := ((hasDerivAt_id' x).const_add 1).rpow_const
      (p := (2/3 : ℝ)) (Or.inl hp.ne')
    have df := db.mul dp
    refine ⟨df.differentiableAt, ?_⟩
    rw [show deriv f x = _ from df.deriv, Real.rpow_sub_one hp.ne']
    calc
      _ = (3*(1+x)*b + 2*P x)*x * ((1+x)^(2/3 : ℝ) / (3*(1+x))) := by
        field_simp
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by positivity)
  have hmax : f t ≤ f 0 := by
    rcases le_total t 0 with ht0 | ht0
    · have hm : MonotoneOn f (Set.Ioc (-1) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc (-1) 0)
        · exact fun x hx => (hf x hx.1).1.continuousAt.continuousWithinAt
        · rw [interior_Ioc]
          exact fun x hx => (hf x hx.1).1.differentiableWithinAt
        · rw [interior_Ioc]
          intro x hx
          by_contra! hn
          exact (hf x hx.1).2.not_gt (mul_pos_of_neg_of_neg hn hx.2)
      exact hm ⟨ht,ht0⟩ ⟨by norm_num,le_rfl⟩ ht0
    · have hm : AntitoneOn f (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · intro x hx
          exact (hf x (lt_of_lt_of_le (by norm_num) hx)).1.continuousAt.continuousWithinAt
        · rw [interior_Ici]
          intro x hx
          exact (hf x (lt_trans (by norm_num) hx)).1.differentiableWithinAt
        · rw [interior_Ici]
          intro x hx
          by_contra! hn
          exact (hf x (lt_trans (by norm_num) hx)).2.not_gt (mul_pos hn hx)
      exact hm (Set.mem_Ici.mpr le_rfl) ht0 ht0
  have ht' : 0 < 1+t := by linarith
  apply (le_div_iff₀ (by positivity : 0 < (1+t)^(2/3 : ℝ))).mpr
  simpa [f,h0] using hmax

lemma poly5 (t : ℝ) (ht : -1 < t) :
    1 - 2/3*t + 5/9*t^2 - 40/81*t^3 + 110/243*t^4 - 308/729*t^5 ≤ r (1+t) := by
  apply compareP (fun x => 1 - 2/3*x + 5/9*x^2 - 40/81*x^3 + 110/243*x^4 - 308/729*x^5) (by norm_num) _ t ht
  intro x _
  have h := hasDerivAt_id' x
  refine ⟨_, ((((((hasDerivAt_const x (1 : ℝ)).sub ((h).const_mul (2/3))).add ((h.pow 2).const_mul (5/9))).sub ((h.pow 3).const_mul (40/81))).add ((h.pow 4).const_mul (110/243))).sub ((h.pow 5).const_mul (308/729))), ?_⟩
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one]
  linarith only [sq_nonneg (x^3)]

lemma poly7 (t : ℝ) (ht : -1 < t) :
    1 - 2/3*t + 5/9*t^2 - 40/81*t^3 + 110/243*t^4 - 308/729*t^5 + 2618/6561*t^6 - 7480/19683*t^7 ≤ r (1+t) := by
  apply compareP (fun x => 1 - 2/3*x + 5/9*x^2 - 40/81*x^3 + 110/243*x^4 - 308/729*x^5 + 2618/6561*x^6 - 7480/19683*x^7) (by norm_num) _ t ht
  intro x _
  have h := hasDerivAt_id' x
  refine ⟨_, ((((((((hasDerivAt_const x (1 : ℝ)).sub ((h).const_mul (2/3))).add ((h.pow 2).const_mul (5/9))).sub ((h.pow 3).const_mul (40/81))).add ((h.pow 4).const_mul (110/243))).sub ((h.pow 5).const_mul (308/729))).add ((h.pow 6).const_mul (2618/6561))).sub ((h.pow 7).const_mul (7480/19683))), ?_⟩
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one]
  linarith only [sq_nonneg (x^4)]

end PengRow

end

section

namespace PengRow

noncomputable section

def d (z : ℝ) : ℝ := max (3/20) ((z - 561/1000) / z^2)

def χ (t : ℝ) : ℝ := d ((min t (1/t)) ^ (1/3 : ℝ)) * r (max 1 t)

def slope (y : ℝ) : ℝ := (2*y - 0.561/1.05) * 0.850854375 * y^3

def lower (x : ℝ) : ℝ :=
  let a := r x
  let y := (1/x) ^ (1/3 : ℝ)
  if x ≤ 2 then 2*a^2 * d ((min (x-1) (1/x)) ^ (1/3 : ℝ))
  else a * max 0 ((2*y - 0.561/1.05)*0.986645625 - 0.561*1.05 + slope y/2)

def penalty (x : ℝ) : ℝ := if x ≤ 2 then 0 else 0.4*(r x)^2

end

end PengRow

end

section

namespace PengRow

lemma W_bound {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    1/2 + 11/9*t + 5/18*t^2 + 185/243*t^3 + 55/243*t^4 + 4202/6561*t^5 ≤
      -m t + t^(1/3 : ℝ) := by
  have h1 := poly5 t (by linarith)
  have h2 := poly7 (-t) (by linarith)
  rw [← sub_eq_add_neg] at h2
  have hp : 10/9*t^2 + 220/243*t^4 + 5236/6561*t^6 ≤ r (1-t) + r (1+t) - 2 := by
    linarith only [h2, poly7 t (by linarith)]
  rw [W_identity ht hu]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1
    (by norm_num : (0 : ℝ) ≤ 2))) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+t^2)) (by positivity : 0 ≤ 2*t)))
  field_simp
  linarith only [pow_nonneg ht.le 8, pow_nonneg ht.le 7]

lemma tangentN (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (n : ℕ) :
    a^(n+1) + (n+1 : ℝ) * a^n * (x-a) ≤ x^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ x (n+1)]
    have h := mul_le_mul_of_nonneg_right ih hx
    refine le_trans ?_ h
    have hp : 0 ≤ (n+1 : ℝ)*a^n*(x-a)^2 := by positivity
    rw [pow_succ a (n+1), pow_succ a n]
    linarith only [hp]

set_option maxHeartbeats 600000 in
lemma psi_poly (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    d z ≤ 1/2 - z + 11/9*z^3 + 5/18*z^6 + 185/243*z^9 +
      55/243*z^12 + 4202/6561*z^15 := by
  apply max_le
  · have h := mul_nonneg (sq_nonneg (z-0.522)) (by positivity : 0 ≤ z+1.044)
    linarith only [h, hu, pow_nonneg hz.le 6, pow_nonneg hz.le 9,
      pow_nonneg hz.le 12, pow_nonneg hz.le 15]
  · apply (div_le_iff₀ (sq_pos_of_pos hz)).mpr
    have q : 0 ≤ 11/9*(z^3+2*0.683*z^2+3*0.683^2*z+4*0.683^3) - z - 2*0.683 + 1/2 := by
      linarith only [hz, sq_nonneg z, pow_nonneg hz.le 3]
    have h := mul_nonneg q (sq_nonneg (z-0.683))
    have ha := tangentN z 0.683 hz.le (by norm_num)
    have h₈ := ha 7
    have h₁₁ := ha 10
    have h₁₄ := ha 13
    have h₁₇ := ha 16
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h₈ h₁₁ h₁₄ h₁₇
    linarith only [h, hu, h₈, h₁₁, h₁₄, h₁₇]

lemma psi_small {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    d (t^(1/3 : ℝ)) ≤ -m t := by
  let z := t^(1/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos ht _
  have hu' : z ≤ 1 := Real.rpow_le_one ht.le hu.le (by norm_num)
  have hp := psi_poly z hz hu'
  have hw := W_bound ht hu
  have h3 : z^3 = t := root_three ht.le
  change _ ≤ -m t + z at hw
  rw [← h3] at hw
  change d z ≤ -m t
  rw [← h3]
  linarith only [hp, hw]

end PengRow

end

section

namespace PengRow

lemma r_ratio {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) :
    r t * r (a/t) = r a := by
  unfold r
  rw [Real.div_rpow ha ht.le]
  have hp := Real.rpow_pos_of_pos ht (2/3 : ℝ)
  rw [one_div_div, ← mul_div_assoc, one_div_mul_cancel hp.ne']

lemma m_recip {t : ℝ} (ht : 1 < t) : r t * m (1/t) = m t := by
  have ht₀ : 0 < t := by linarith
  have a : r t * r (1/t) = 1 := by
    rw [r_ratio ht₀ (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num [r]
  have b : r t * r (1+1/t) = r (1+t) := by
    rw [show 1+1/t = (1+t)/t by field_simp; ring, r_ratio ht₀ (by positivity)]
  have c : r t * r |1-1/t| = r |1-t| := by
    rw [abs_of_pos (sub_pos.mpr ((div_lt_one ht₀).mpr ht)), abs_of_neg (sub_neg.mpr ht),
      show 1-1/t = (-(1-t))/t by field_simp; ring, r_ratio ht₀ (by linarith)]
  unfold m
  rw [one_div_div, div_one, mul_sub, mul_sub, mul_add, mul_left_comm _ (k t), a, b, c]
  ring

lemma gain_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ χ t := by
  have hb : 0 < max 1 t := lt_of_lt_of_le ht (le_max_right _ _)
  exact mul_nonneg ((show (0 : ℝ) ≤ 3/20 by norm_num).trans (le_max_left _ _))
    (by unfold r; positivity)

lemma gain_upper (t : ℝ) (ht : 0 < t) : χ t ≤ r (1+t) := by
  let z := (min t (1/t))^(1/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos (lt_min ht (by positivity)) _
  have hd : d z ≤ 1/2 := by
    apply max_le (by norm_num)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sq_nonneg (z-1)]
  let a := max 1 t
  have ha : 0 < a := ht.trans_le (le_max_right _ _)
  have hr : (1+t)^(2/3 : ℝ) ≤ 2 * a^(2/3 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ 1+t)
      (show 1+t ≤ 2*a by linarith only [show 1 ≤ a from le_max_left _ _,
        show t ≤ a from le_max_right _ _]) (by norm_num : (0 : ℝ) ≤ 2/3)).trans ?_
    rw [Real.mul_rpow (by norm_num) ha.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  refine (mul_le_mul_of_nonneg_right hd (by unfold r; positivity : 0 ≤ r a)).trans ?_
  convert one_div_le_one_div_of_le (by positivity : 0 < (1+t)^(2/3 : ℝ)) hr using 1
  · unfold r
    ring
  · rfl

lemma gain_clip (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : χ t ≤ -m t := by
  rcases lt_or_gt_of_ne hne with hu | hu
  · have hs : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using hu.le)
    rw [χ, min_eq_left (hu.le.trans hs), max_eq_left hu.le, show r 1 = 1 by norm_num [r],
      mul_one]
    exact psi_small ht hu
  · have hs := (div_lt_one ht).mpr hu
    rw [χ, min_eq_right (hs.trans hu).le, max_eq_right hu.le, mul_comm, ← m_recip hu, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (psi_small (by positivity) hs) (by unfold r; positivity)

end PengRow

end

-- The finite matrix, including its diagonal and both cutoff conventions.
section

open Finset

namespace PengRow

private lemma scale_kernel :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun a b =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ a b : ℕ, 0 < b → K a b = k ((a : ℝ)/b) := by
  intro w K a b hb
  have hy : 0 < (b : ℝ) := by exact_mod_cast hb
  have hs : (b : ℝ)^3 * w b / w (a+b) =
      (b : ℝ)^3 * (1 / (1 + (a : ℝ)/b) ^ (5/3 : ℝ)) := by
    have e : 1 + (a : ℝ)/b = ((a+b : ℕ) : ℝ)/b := by
      rw [Nat.cast_add, add_div, div_self hy.ne', add_comm]
    rw [e, Real.div_rpow (Nat.cast_nonneg _) hy.le, one_div_div, mul_div_assoc]
  have hd : (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) =
      (b : ℝ)^3 * (max (1 - (a : ℝ)/b) 0) ^ (4/3 : ℝ) := by
    by_cases hab : a < b
    · let z : ℝ := ((b-a : ℕ) : ℝ)
      have hz : 0 < z := by
        dsimp only [z]
        exact_mod_cast Nat.sub_pos_of_lt hab
      have ez : 1 - (a : ℝ)/b = z/b := by
        dsimp only [z]
        rw [Nat.cast_sub hab.le, sub_div, div_self hy.ne']
      rw [if_pos hab, ez, max_eq_left (div_pos hz hy).le, Real.div_rpow hz.le hy.le]
      change z^3 * (b : ℝ)^(5/3 : ℝ) / z^(5/3 : ℝ) = _
      have cube : (b : ℝ)^3 = (b : ℝ)^(5/3 : ℝ) * (b : ℝ)^(4/3 : ℝ) := by
        rw [← Real.rpow_add hy, show (5/3 : ℝ) + 4/3 = 3 by norm_num, Real.rpow_ofNat]
      rw [mul_comm (z^3), mul_div_assoc, ← Real.rpow_ofNat z 3, ← Real.rpow_sub hz,
        show (3 : ℝ) - 5/3 = 4/3 by norm_num, cube, mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']
    · have hba : (b : ℝ) ≤ a := by exact_mod_cast le_of_not_gt hab
      have h : 1 - (a : ℝ)/b ≤ 0 := sub_nonpos.mpr ((one_le_div hy).mpr hba)
      rw [if_neg hab, max_eq_right h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0),
        mul_zero]
  have den : 2 * (a : ℝ) * (b : ℝ)^2 = (b : ℝ)^3 * (2 * ((a : ℝ)/b)) := by
    field_simp
  dsimp only [K, k]
  rw [hs, hd, den, mul_comm 2 ((b : ℝ)^3), ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (pow_ne_zero 3 hy.ne')]

private lemma scale_r {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    r x = r y * r (x/y) := by
  unfold r
  rw [Real.div_rpow hx hy.le, one_div_div, ← mul_div_assoc,
    one_div_mul_cancel (Real.rpow_pos_of_pos hy _).ne']

private lemma scale_difference {i j : ℕ} (hi : 0 < (i : ℝ)) :
    (((i-j)+(j-i) : ℕ) : ℝ) / i = |1 - (j : ℝ) / i| := by
  have e : (((i-j)+(j-i) : ℕ) : ℝ) = |(i : ℝ)-j| := by
    rcases le_total j i with h | h
    · have h' : (j : ℝ) ≤ i := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' : (i : ℝ) ≤ j := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h')]
  have ed : 1 - (j : ℝ)/i = ((i : ℝ)-j)/i := by rw [sub_div, div_self hi.ne']
  rw [e, ed, abs_div, abs_of_pos hi]

lemma rescale (χ : ℝ → ℝ)
    (χ₀ : ∀ t : ℝ, 0 < t → 0 ≤ χ t)
    (χ₁ : ∀ t : ℝ, 0 < t → χ t ≤ r (1+t))
    (χ₂ : ∀ t : ℝ, 0 < t → t ≠ 1 → χ t ≤ -m t)
    (bound : ∀ i N : ℕ, 0 < i → i ≤ N →
      let a := r ((N : ℝ) / i)
      (1+a) * (3/8 * (i : ℝ)^(2/3 : ℝ) + i*a/6) ≤
        ∑ j ∈ Icc 1 N, (let t := (j : ℝ) / i
          F t + a * G t + if N < i+j then χ t * (r t+a) else 0)) :
    OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H1
  intro w K N _ I h u b M i hi
  obtain ⟨hi₀, hiN⟩ := mem_Icc.mp hi
  have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i from hi₀)
  let s := r i
  let a := r ((N : ℝ) / i)
  have hs : 0 < s := by dsimp only [s, r]; positivity
  have hN : r N = s*a := scale_r (Nat.cast_nonneg N) hip
  have hh (z : ℕ) (hz : z ≤ N) : h z = s * r ((z : ℝ) / i) := by
    rw [← scale_r (Nat.cast_nonneg z) hip]
    by_cases hz₀ : z = 0
    · subst z
      simp [h, I, r, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
    · have hm : z ∈ I := mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz₀, hz⟩
      exact if_pos hm
  have hu (z : ℕ) : u z = h z + s*a := by
    change h z + r N = _
    rw [hN]
  have hhi : h i = s := if_pos hi
  have hui : u i = s*(1+a) := by rw [hu, hhi, mul_add, mul_one]
  have hb : b i = s * (3/8 * (i : ℝ)^(2/3 : ℝ) + i*a/6) := by
    have hc : s * (i : ℝ)^(2/3 : ℝ) = 1 :=
      one_div_mul_cancel (Real.rpow_pos_of_pos hip _).ne'
    rw [mul_add, mul_left_comm s (3/8), hc, mul_one,
      show s * ((i : ℝ)*a/6) = (i : ℝ)*(s*a)/6 by ring, ← hN]
    dsimp only [b, r]
    rw [div_mul_eq_div_div_swap, ← div_eq_mul_one_div]
  have lhs : b i * u i = s^2 * ((1+a) * (3/8 * (i : ℝ)^(2/3 : ℝ) + i*a/6)) := by
    rw [hb, hui]
    ring
  rw [lhs]
  refine (mul_le_mul_of_nonneg_left (bound i N hi₀ hiN) (sq_nonneg s)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  obtain ⟨hj₀, hjN⟩ := mem_Icc.mp hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj₀)
  let t := (j : ℝ) / i
  let c := if N < i+j then χ t else 0
  have ht : 0 < t := div_pos hjp hip
  have hkj : K j i = k t := scale_kernel j i hi₀
  have hki : K i j = k (1/t) := by
    dsimp only [t]
    rw [one_div_div]
    exact scale_kernel i j hj₀
  have hhj : h j = s * r t := hh j hjN
  have huj : u j = s * (r t + a) := by rw [hu, hhj, mul_add]
  have hdiff : h ((i-j)+(j-i)) = s * r |1-t| := by
    rw [hh _ (by omega), scale_difference hip]
  have hsum : h (i+j) = if N < i+j then 0 else s * r (1+t) := by
    by_cases he : N < i+j
    · have hn : i+j ∉ I := fun hmem => he.not_ge (mem_Icc.mp hmem).2
      rw [if_pos he]
      exact if_neg hn
    · rw [if_neg he, hh _ (le_of_not_gt he), Nat.cast_add, add_div, div_self hip.ne']
  have hm : s * (m t+c) ≤ M i j := by
    dsimp only [M]
    rw [hki, hkj, hhj, hhi, hdiff, hsum]
    dsimp only [c, m]
    by_cases he : N < i+j
    · rw [if_pos he, if_pos he]
      linarith only [mul_le_mul_of_nonneg_left (χ₁ t ht) hs.le]
    · rw [if_neg he, if_neg he]
      exact le_of_eq (by ring)
  have hclip : s * (m t+c) ≤ (if i = j then M i j else min 0 (M i j)) := by
    split
    · exact hm
    next hij =>
      have hne : t ≠ 1 := by
        intro he
        have hji : (j : ℝ) = i := (div_eq_one_iff_eq hip.ne').mp he
        exact hij (by exact_mod_cast hji.symm)
      have hc : c ≤ χ t := by
        dsimp only [c]
        split
        · exact le_rfl
        · exact χ₀ t ht
      have hn : m t+c ≤ 0 := by linarith only [hc, χ₂ t ht hne]
      exact le_min (mul_nonpos_of_nonneg_of_nonpos hs.le hn) hm
  have huj₀ : 0 ≤ u j := by
    rw [huj]
    dsimp only [a, r]
    positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hclip huj₀))
  change s^2 * (F t + a*G t + if N < i+j then χ t * (r t+a) else 0) ≤
    K j i * h j * u i + s * (m t+c) * u j
  rw [hkj, hhj, hui, huj,
    show (if N < i+j then χ t * (r t+a) else 0) = c * (r t+a) by
      dsimp only [c]
      split <;> simp]
  unfold F G
  exact le_of_eq (by ring)

end PengRow

end

-- The gain from terms which cross the cutoff.
section

open Finset

namespace PengRow

private lemma cut_d_nonneg (z : ℝ) : 0 ≤ d z :=
  le_trans (by norm_num : (0 : ℝ) ≤ 3/20) (le_max_left _ _)

private lemma cut_d_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    d p ≤ d q := by
  rcases hp.eq_or_lt with e | h
  · subst p
    rw [d, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 3/20)]
    exact le_max_left _ _
  have hq₀ := h.trans_le hpq
  have hs : 0 ≤ (561/1000)*(p+q)-p*q := by
    linarith only [mul_nonneg h.le (sub_nonneg.mpr hq),
      mul_nonneg hq₀.le (sub_nonneg.mpr (hpq.trans hq)), h, hq₀]
  unfold d
  apply max_le_max le_rfl
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hpq) hs]

private lemma cut_r_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : r q ≤ r p :=
  one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow hp.le hpq (by norm_num))

private lemma cut_near {x t : ℝ} (hx : 1 ≤ x) (ht : 0 < t) (hxt : x-1 ≤ t)
    (htx : t ≤ x) :
    2*(r x)^2*d ((min (x-1) (1/x))^(1/3 : ℝ)) ≤ χ t * (r t+r x) := by
  have hx₀ := ht.trans_le htx
  have hp : 0 ≤ min (x-1) (1/x) :=
    le_min (sub_nonneg.mpr hx) (by positivity)
  have hpq := min_le_min hxt (one_div_le_one_div_of_le ht htx)
  have hq : min t (1/t) ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans ((div_le_one ht).mpr h)
  have hd := cut_d_mono (Real.rpow_nonneg hp _)
    (Real.rpow_le_rpow hp hpq (by norm_num : (0 : ℝ) ≤ 1/3))
    (Real.rpow_le_one (hp.trans hpq) hq (by norm_num))
  have hr : 0 ≤ r x := by unfold r; positivity
  have hm : 0 < max 1 t := ht.trans_le (le_max_right _ _)
  have hrm := cut_r_mono hm (max_le hx htx)
  have hc : 0 ≤ χ t := mul_nonneg (cut_d_nonneg _) (hr.trans hrm)
  calc
    _ = d ((min (x-1) (1/x))^(1/3 : ℝ)) * r x * (r x+r x) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hd hrm hr (cut_d_nonneg _))
      (add_le_add (cut_r_mono ht htx) le_rfl) (add_nonneg hr hr) hc

private lemma cut_tangent {u : ℝ} (hu : 0 < u) :
    0.986645625 + 0.850854375 * (1-1/u^3) ≤ u^2 := by
  have h := mul_nonneg (sq_nonneg (u-1.05))
    (show 0 ≤ u^3 + 2.1*u^2 + 1.47*u + 0.77175 by positivity)
  field_simp
  linarith only [h]

private lemma cut_line {u y z q : ℝ} (hu : 0 < u) (hy : 0 < y) (hq : 0 ≤ q)
    (hz : z = y*u) (he : 1-1/u^3 = q*y^3) :
    (2*y-0.561/1.05)*0.986645625 - 0.561*1.05 + slope y*q ≤
      (1+u^2)*(z^2*d z) := by
  have hz₀ : 0 < z := hz.symm ▸ mul_pos hy hu
  have hzd : 0 ≤ z^2*d z := mul_nonneg (sq_nonneg _) (cut_d_nonneg z)
  unfold slope
  rw [show (2*y-0.561/1.05)*0.986645625 - 0.561*1.05 +
      (2*y-0.561/1.05)*0.850854375*y^3*q =
      (2*y-0.561/1.05)*(0.986645625 + 0.850854375*(q*y^3)) - 0.561*1.05 by ring]
  rcases le_total (2*y-0.561/1.05) 0 with hc | hc
  · have hn := mul_nonpos_of_nonpos_of_nonneg hc
      (show 0 ≤ 0.986645625 + 0.850854375*(q*y^3) by positivity)
    exact le_trans (by linarith only [hn]) (mul_nonneg (by positivity) hzd)
  have hfrac : z - 561/1000 ≤ z^2*d z := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < z^2)).mp (le_max_right _ _)
  have hu' : 2*u ≤ 1+u^2 := by linarith only [sq_nonneg (u-1)]
  rw [← he]
  calc
    _ ≤ (2*y-0.561/1.05)*u^2 - 0.561*1.05 :=
      sub_le_sub (mul_le_mul_of_nonneg_left (cut_tangent hu) hc) le_rfl
    _ ≤ 2*u*(z-561/1000) := by rw [hz]; linarith only [sq_nonneg (u-1.05)]
    _ ≤ 2*u*(z^2*d z) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' hzd

private lemma cut_root_sq {x : ℝ} (hx : 0 < x) :
    ((1/x)^(1/3 : ℝ))^2 = r x := by
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1/x),
    show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num,
    Real.div_rpow (by norm_num) hx.le, Real.one_rpow, r]

private lemma cut_far {x t : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) :
    let y := (1/x)^(1/3 : ℝ)
    r x * ((2*y-0.561/1.05)*0.986645625 - 0.561*1.05 + slope y*(x-t)) ≤
      χ t * (r t+r x) := by
  intro y
  let u := (x/t)^(1/3 : ℝ)
  let z := (1/t)^(1/3 : ℝ)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hx := ht₀.trans_le htx
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hz : z = y*u := by
    dsimp only [z, y, u]
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1/x) (by positivity : (0 : ℝ) ≤ x/t),
      ← mul_div_assoc, one_div_mul_cancel hx.ne']
  have hu₃ : u^3 = x/t := root_three (by positivity)
  have hy₃ : y^3 = 1/x := root_three (by positivity)
  have he : 1-1/u^3 = (x-t)*y^3 := by
    rw [hu₃, hy₃, one_div_div]
    field_simp
  have hz₂ : z^2 = r t := cut_root_sq ht₀
  have hy₂ : y^2 = r x := cut_root_sq hx
  have hr : r t = r x * u^2 := by rw [← hz₂, ← hy₂, hz, mul_pow]
  have hr₀ : 0 ≤ r x := by rw [← hy₂]; exact sq_nonneg _
  have hm : 1/t ≤ t := ((div_le_one ht₀).mpr ht).trans ht
  rw [χ, max_eq_right ht, min_eq_right hm]
  calc
    _ ≤ r x * ((1+u^2)*(z^2*d z)) :=
      mul_le_mul_of_nonneg_left (cut_line hu hy (sub_nonneg.mpr htx) hz he) hr₀
    _ = d z * r t * (r t+r x) := by rw [hz₂, hr]; ring

private lemma cut_slope {x : ℝ} (hx : 2 < x) :
    slope ((1/x)^(1/3 : ℝ)) ≤ 0.8*r x := by
  let y := (1/x)^(1/3 : ℝ)
  have hx₀ : 0 < x := by linarith only [hx]
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hy₃ : y^3 = 1/x := root_three (by positivity)
  have hy₈ : y ≤ 0.8 := by
    by_contra! hh
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.8) hh.le 3
    rw [hy₃] at h
    linarith only [h, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hx.le]
  have hc : 2*y-0.561/1.05 ≤ 1.1 := by linarith only [hy₈]
  have hl : (2*y-0.561/1.05)*0.850854375*y ≤ 0.8 := by
    linarith only [mul_le_mul hc hy₈ hy.le (by norm_num)]
  have hy₂ : y^2 = r x := cut_root_sq hx₀
  change slope y ≤ 0.8*r x
  rw [slope, ← hy₂]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg y)]

private lemma cut_linear_sum (n : ℕ) (A B : ℝ) :
    (∑ k ∈ range n, (A + B*k)) = n*A + B*n*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

lemma cutoff_sum (i N : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
    let x := (N : ℝ) / i
    i * lower x - penalty x ≤ ∑ j ∈ Icc 1 N,
      (if N < i+j then χ ((j : ℝ)/i) * (r ((j : ℝ)/i) + r x) else 0) := by
  intro x
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  have hx : 1 ≤ x := (one_le_div hip).mpr (by exact_mod_cast hiN)
  have hr : 0 ≤ r x := by unfold r; positivity
  let t (k : ℕ) := x - (k : ℝ)/i
  have ht (k : ℕ) (hk : k ∈ range i) : 0 < t k ∧ x-1 ≤ t k ∧ t k ≤ x := by
    have hk₁ : (k : ℝ)/i < 1 := (div_lt_one hip).mpr (by exact_mod_cast mem_range.mp hk)
    exact ⟨sub_pos.mpr (hk₁.trans_le hx), sub_le_sub_left hk₁.le _,
      sub_le_self _ (by positivity)⟩
  have hsum : (∑ j ∈ Icc 1 N,
      (if N < i+j then χ ((j : ℝ)/i) * (r ((j : ℝ)/i) + r x) else 0)) =
      ∑ k ∈ range i, χ (t k) * (r (t k) + r x) := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun k _ => N-k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      rw [mem_filter, mem_Icc]
      omega
    · intro a ha b hb he
      rw [mem_range] at ha hb
      omega
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      refine ⟨N-j, mem_range.mpr (by omega), ?_⟩
      omega
    · intro k hk
      have hkN := (mem_range.mp hk).le.trans hiN
      dsimp only [t, x]
      rw [Nat.cast_sub hkN, sub_div]
  rw [hsum]
  dsimp only [lower, penalty]
  by_cases hx₂ : x ≤ 2
  · rw [if_pos hx₂, if_pos hx₂, sub_zero]
    calc
      _ = ∑ _k ∈ range i, 2*(r x)^2*d ((min (x-1) (1/x))^(1/3 : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro k hk
        obtain ⟨hp, hl, hu⟩ := ht k hk
        exact cut_near hx hp hl hu
  rw [if_neg hx₂, if_neg hx₂]
  let y := (1/x)^(1/3 : ℝ)
  let b := (2*y-0.561/1.05)*0.986645625 - 0.561*1.05
  change (i : ℝ) * (r x * max 0 (b + slope y/2)) - 0.4*(r x)^2 ≤ _
  rcases le_total (b + slope y/2) 0 with h | h
  · rw [max_eq_left h, mul_zero, mul_zero]
    refine le_trans (sub_nonpos.mpr (by positivity)) (sum_nonneg ?_)
    intro k hk
    have hp := (ht k hk).1
    rw [χ]
    exact mul_nonneg (mul_nonneg (cut_d_nonneg _) (by unfold r; positivity))
      (add_nonneg (by unfold r; positivity) hr)
  rw [max_eq_right h]
  calc
    _ ≤ ∑ k ∈ range i, (r x*b + (r x*slope y/i)*k) := by
      rw [cut_linear_sum, div_mul_cancel₀ _ hip.ne']
      have hs : slope y ≤ 0.8*r x := cut_slope (lt_of_not_ge hx₂)
      linarith only [mul_le_mul_of_nonneg_left hs hr]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro k hk
      obtain ⟨_, hl, hu⟩ := ht k hk
      have ht₁ : 1 ≤ t k := by linarith only [hl, hx₂]
      have he : x-t k = (k : ℝ)/i := by dsimp only [t]; ring
      calc
        _ = r x * (b + slope y*(x-t k)) := by rw [he]; ring
        _ ≤ _ := cut_far ht₁ hu

end PengRow

end

-- Control of the error in the positive sums.
section

open MeasureTheory
namespace PengRow
noncomputable section

def avgA (t u : ℝ) : ℝ := (5/6) * (1+t*u)^(-(8/3 : ℝ))
def kA (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, avgA t u
def kB (t : ℝ) : ℝ :=
  if t = 0 then 2/3 else (1 - (max (1-t) 0) ^ (4/3 : ℝ)) / (2*t)

end

lemma avgA_int {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (avgA t) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply continuousOn_const.mul
  refine (continuousOn_const.add (continuousOn_const.mul (continuousOn_id' _))).rpow_const ?_
  intro u hu
  have h := hu.1
  exact Or.inl (by dsimp; positivity)

lemma kA_zero : kA 0 = 5/6 := by
  simp [kA, avgA, intervalIntegral.integral_const]

lemma kA_formula {t : ℝ} (ht : 0 < t) :
    kA t = (1 - 1 / (1+t)^(5/3 : ℝ))/(2*t) := by
  let f (u : ℝ) := (1 - (1+t*u)^(-(5/3 : ℝ))) / (2*t)
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (avgA t u) u := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro u hu
    have h₀ := hu.1
    have hp : 0 < 1+t*u := by positivity
    have h1 := (((hasDerivAt_id' u).const_mul t).const_add 1).rpow_const
      (p := -(5/3 : ℝ)) (Or.inl hp.ne')
    have h2 := ((hasDerivAt_const u (1 : ℝ)).sub h1).div_const (2*t)
    apply h2.congr_deriv
    unfold avgA
    rw [show -(5/3 : ℝ)-1 = -(8/3 : ℝ) by norm_num]
    field_simp
    ring
  rw [kA, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (avgA_int ht.le)]
  simp [f, Real.rpow_neg (show 0 ≤ 1+t by positivity), one_div]

lemma reciprocal_mix {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    (a*x+b*y)⁻¹ ≤ a*x⁻¹+b*y⁻¹ := by
  have hd : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, zero_add] at hs
      rw [hs]
      positivity
    · positivity
  have he : (a*x⁻¹+b*y⁻¹)*(a*x+b*y)-1 = a*b*(x-y)^2/(x*y) := by
    rw [show 1 = (a+b)^2 by rw [hs]; norm_num]
    field_simp
    ring
  rw [← one_div]
  apply (div_le_iff₀ hd).mpr
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ a*b*(x-y)^2/(x*y)))

lemma chordA {x y a b u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    avgA (a*x+b*y) u ≤ a*avgA x u + b*avgA y u := by
  let X := 1+x*u
  let Y := 1+y*u
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hD : 1+(a*x+b*y)*u = a*X+b*Y := by dsimp [X,Y]; linarith
  have hD' : 0 < a*X+b*Y := hD ▸ (by positivity : 0 < 1+(a*x+b*y)*u)
  have h := (convexOn_rpow (show (1:ℝ) ≤ 8/3 by norm_num)).2
    (x:=X⁻¹) (y:=Y⁻¹) (by exact Set.mem_Ici.mpr (by positivity))
    (by exact Set.mem_Ici.mpr (by positivity)) ha hb hs
  simp only [smul_eq_mul] at h
  have ht := (Real.rpow_le_rpow (by positivity : 0 ≤ (a*X+b*Y)⁻¹)
    (reciprocal_mix hX hY ha hb hs) (by norm_num : (0:ℝ) ≤ 8/3)).trans h
  rw [Real.inv_rpow hD'.le, Real.inv_rpow hX.le, Real.inv_rpow hY.le] at ht
  unfold avgA
  rw [hD, Real.rpow_neg hD'.le, Real.rpow_neg hX.le, Real.rpow_neg hY.le]
  linarith only [ht]

lemma kA_convex : ConvexOn ℝ (Set.Ici 0) kA := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hs
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul, kA]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((avgA_int hx).const_mul a) ((avgA_int hy).const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (avgA_int (by positivity)) (((avgA_int hx).const_mul a).add ((avgA_int hy).const_mul b)) ?_
  exact fun _ hu => chordA hx hy hu.1 ha hb hs

lemma kA_anti : AntitoneOn kA (Set.Ici 0) := by
  intro x hx y hy hxy
  refine intervalIntegral.integral_mono_on zero_le_one (avgA_int hy) (avgA_int hx) ?_
  intro u hu
  have hxu : 0 ≤ x*u := mul_nonneg hx hu.1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by linarith : 0 < 1+x*u)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hxy hu.1))
    (by norm_num : -(8/3 : ℝ) ≤ 0)) (by norm_num)

end PengRow

end

section

namespace PengRow

lemma kB_left {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let z := (1-t)^(1/3 : ℝ)
    kB t = (1 + z^3/(1+z+z^2))/2 := by
  dsimp only
  rcases ht.eq_or_lt with h | h
  · subst t; norm_num [kB]
  let z := (1-t)^(1/3 : ℝ)
  have h₀ : 0 ≤ z := Real.rpow_nonneg (sub_nonneg.mpr hu) _
  have hz : z^3 = 1-t := root_three (sub_nonneg.mpr hu)
  have hz4 : (1-t)^(4/3 : ℝ) = z^4 := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast (sub_nonneg.mpr hu)]
    norm_num
  rw [kB, if_neg h.ne', max_eq_left (sub_nonneg.mpr hu), hz4]
  change (1-z^4)/(2*t) = (1+z^3/(1+z+z^2))/2
  field_simp
  rw [show t = 1-z^3 by linarith only [hz]]
  ring

lemma kB_right {t : ℝ} (ht : 1 ≤ t) : kB t = 1/(2*t) := by
  rw [kB, if_neg (by linarith), max_eq_right (sub_nonpos.mpr ht),
      Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0), sub_zero]

lemma kB_loss {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    t/9 ≤ 2/3 - kB t ∧ 2/3 - kB t ≤ t/6 := by
  let z := (1-t)^(1/3 : ℝ)
  have h₀ : 0 ≤ z := Real.rpow_nonneg (sub_nonneg.mpr hu) _
  have h₁ : z ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hu) (by linarith) (by norm_num)
  have hz : z^3 = 1-t := root_three (sub_nonneg.mpr hu)
  rw [kB_left ht hu]
  change t/9 ≤ 2/3 - (1+z^3/(1+z+z^2))/2 ∧ 2/3 - (1+z^3/(1+z+z^2))/2 ≤ t/6
  rw [show t = 1-z^3 by linarith only [hz]]
  constructor
  · have hw : 0 ≤ (z-1)^2 * (2*z^3+6*z^2+3*z+1) := by positivity
    field_simp
    linarith only [hw]
  · have hw : 0 ≤ z^3*(1-z)*(z+2) := by
      have := sub_nonneg.mpr h₁
      positivity
    field_simp
    linarith only [hw]

lemma kB_anti_small {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    kB y ≤ kB x := by
  rw [kB_left (hx.trans hxy) hy, kB_left hx (hxy.trans hy)]
  let p := (1-y)^(1/3 : ℝ)
  let q := (1-x)^(1/3 : ℝ)
  have hp : 0 ≤ p := Real.rpow_nonneg (sub_nonneg.mpr hy) _
  have hpq : p ≤ q :=
    Real.rpow_le_rpow (sub_nonneg.mpr hy) (by linarith) (by norm_num)
  have hq := hp.trans hpq
  have hs : p^3/(1+p+p^2) ≤ q^3/(1+q+q^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [pow_le_pow_left₀ hp hpq 3,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq 2) (mul_nonneg hp hq),
      mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ p^2*q^2)]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl hs) (by norm_num)

lemma kB_anti_large {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    kB y ≤ kB x := by
  rw [kB_right hx, kB_right (hx.trans hxy)]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma kB_anti : AntitoneOn kB (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases le_total y 1 with hy | hy
  · exact kB_anti_small hx hxy hy
  rcases le_total x 1 with hx' | hx'
  · exact (kB_anti_large le_rfl hy).trans (kB_anti_small hx hx' le_rfl)
  exact kB_anti_large hx' hxy

lemma kernel_split {t : ℝ} (ht : 0 < t) : k t = kA t + kB t := by
  rw [k, kA_formula ht, kB, if_neg ht.ne']
  ring

lemma k_anti : AntitoneOn k (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [kernel_split hx, kernel_split hy]
  exact add_le_add (kA_anti (Set.Ioi_subset_Ici_self hx) (Set.Ioi_subset_Ici_self hy) hxy)
    (kB_anti (Set.Ioi_subset_Ici_self hx) (Set.Ioi_subset_Ici_self hy) hxy)

lemma kA_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kA x := by
  refine intervalIntegral.integral_nonneg zero_le_one ?_
  intro u hu
  have := hu.1
  unfold avgA
  positivity

lemma kB_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kB x := by
  rcases le_total x 1 with h|h
  · rw [kB_left hx h]
    have := sub_nonneg.mpr h
    positivity
  · rw [kB_right h]
    have : 0 < x := lt_of_lt_of_le zero_lt_one h
    positivity

lemma k_bound (t : ℝ) (ht : 0 < t) : 0 ≤ k t ∧ k t ≤ 3/2 := by
  rw [kernel_split ht]
  refine ⟨add_nonneg (kA_pos ht.le) (kB_pos ht.le), ?_⟩
  refine (add_le_add (kA_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le)
    (kB_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le)).trans ?_
  norm_num [kA_zero, kB]

lemma k_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable k MeasureTheory.volume 0 x := by
  have hs : Set.uIcc 0 x ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le hx]
    exact Set.Icc_subset_Ici_self
  refine (((kA_anti.mono hs).intervalIntegrable).add
    (kB_anti.mono hs).intervalIntegrable).congr ?_
  rw [Set.uIoc_of_le hx]
  exact fun t ht => (kernel_split ht.1).symm

end PengRow

end

section

open MeasureTheory
namespace PengRow

lemma r_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable r volume 0 x := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
    (by norm_num : -1 < -(2/3 : ℝ))).congr_uIoo ?_
  rw [Set.uIoo_of_le hx]
  intro t ht
  simp only [r, Real.rpow_neg ht.1.le, one_div]

lemma Q_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable Q volume 0 x := by
  have hr := r_int x hx
  have hm := (k_int x hx).aestronglyMeasurable_restrict_uIoc.mul
    hr.aestronglyMeasurable_restrict_uIoc
  refine (hr.const_mul (3/2)).mono_fun' hm ?_
  rw [Set.uIoc_of_le hx]
  refine (ae_restrict_mem measurableSet_Ioc).mono ?_
  intro t ht
  obtain ⟨h₀,h₁⟩ := k_bound t ht.1
  have h : 0 ≤ r t := div_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)
  change ‖k t * r t‖ ≤ 3/2 * r t
  rw [Real.norm_of_nonneg (mul_nonneg h₀ h)]
  exact mul_le_mul_of_nonneg_right h₁ h

lemma mix_bound {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (h : y ≤ x) (h' : v ≤ u) :
    (a*x+b*y)*(a*u+b*v) ≤ a*(x*u)+b*(y*v) := by
  have hn := mul_nonneg (mul_nonneg ha hb)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))
  calc
    _ ≤ (a+b) * (a*(x*u)+b*(y*v)) := by linarith only [hn]
    _ = _ := by rw [hs, one_mul]

lemma span_le {f : ℝ → ℝ} {u v X Y : ℝ} (huv : u < v)
    (hf : IntervalIntegrable f volume u v)
    (h : ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 → f (p*u+q*v) ≤ p*X+q*Y) :
    (∫ t in u..v, f t) ≤ (v-u)*(X+Y)/2 := by
  let A := (v*X-u*Y)/(v-u)
  let B := (Y-X)/(v-u)
  have hc : IntervalIntegrable (fun _ => A) volume u v := intervalIntegrable_const
  have hd : IntervalIntegrable (fun t => B*t) volume u v :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hpos : 0 < v-u := sub_pos.mpr huv
  calc
    _ ≤ ∫ t in u..v, A + B*t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo huv.le hf (hc.add hd) ?_
      intro t ht
      have h₁ := sub_pos.mpr ht.1
      have h₂ := sub_pos.mpr ht.2
      have hh := h ((v-t)/(v-u)) ((t-u)/(v-u)) (by positivity) (by positivity)
        (by field_simp; ring)
      rw [show (v-t)/(v-u)*u + (t-u)/(v-u)*v = t by field_simp; ring] at hh
      refine hh.trans_eq ?_
      dsimp only [A,B]
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hc hd, intervalIntegral.integral_const,
        smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
      dsimp only [A,B]
      field_simp
      ring

end PengRow

end

section

open MeasureTheory
namespace PengRow

noncomputable def topB (t : ℝ) : ℝ := kB (min t 1)
noncomputable def topK (t : ℝ) : ℝ := kA t + kB t

lemma topK_eq {t : ℝ} (ht : 0 < t) : topK t = k t := (kernel_split ht).symm

lemma topB_fall {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : topB v ≤ topB u :=
  kB_anti (Set.mem_Ici.mpr (le_min hu zero_le_one))
    (Set.mem_Ici.mpr (le_min (hu.trans huv) zero_le_one)) (min_le_min huv le_rfl)

lemma segment_kernel {u v p q : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (side : v ≤ 1 ∨ 1 ≤ u) (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) :
    k (p*u+q*v) ≤ p*topK u + q*(topK v+(topB u-topB v)) ∧
    topK v+(topB u-topB v) ≤ topK u := by
  have hv := hu.trans_lt huv
  have ha := kA_convex.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv.le) hp.le hq.le hs
  have hA := kA_anti (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv.le) huv.le
  have hB := kB_anti (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv.le) huv.le
  simp only [smul_eq_mul] at ha
  have hm : u ≤ p*u+q*v := by
    linarith only [mul_le_mul_of_nonneg_left huv.le hq.le, congrArg (fun z => z*u) hs]
  rw [kernel_split (by positivity : 0 < p*u+q*v)]
  unfold topK topB
  rcases side with h|h
  · rw [min_eq_left (huv.le.trans h), min_eq_left h]
    have hb := kB_anti (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (hu.trans hm)) hm
    constructor
    · linarith only [ha, hb, congrArg (fun z => z*kB u) hs]
    · linarith only [hA]
  · rw [min_eq_right h, min_eq_right (h.trans huv.le)]
    have hu' := zero_lt_one.trans_le h
    have hb : kB (p*u+q*v) ≤ p*kB u + q*kB v := by
      rw [kB_right (h.trans hm), kB_right h, kB_right (h.trans huv.le)]
      have hw := reciprocal_mix hu' hv hp.le hq.le hs
      simp only [one_div, mul_inv]
      linarith only [hw]
    constructor
    · linarith only [ha,hb]
    · linarith only [hA,hB]

lemma weighted_segment {u v C : ℝ} (w : ℝ → ℝ)
    (hu : 0 ≤ u) (huv : u < v) (side : v ≤ 1 ∨ 1 ≤ u)
    (hf : IntervalIntegrable (fun t => k t * w t) volume u v)
    (hn : ∀ t : ℝ, u ≤ t → 0 ≤ w t)
    (hd : w v ≤ w u) (hv : w v ≤ C)
    (hc : ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 → w (p*u+q*v) ≤ p*w u+q*w v) :
    (∫ t in u..v, k t*w t) ≤
      (v-u)*(topK u*w u + (topK v*w v + C*(topB u-topB v)))/2 := by
  refine span_le huv hf ?_
  intro p q hp hq hs
  obtain ⟨hs₁,hs₂⟩ := segment_kernel hu huv side hp hq hs
  have h₀ : u ≤ p*u+q*v := by
    linarith only [mul_le_mul_of_nonneg_left huv.le hq.le, congrArg (fun z => z*u) hs]
  have hv' := hu.trans_lt huv
  have hk := (k_bound (p*u+q*v) (by positivity)).1
  refine (mul_le_mul hs₁ (hc p q hp hq hs) (hn _ h₀) (hk.trans hs₁)).trans ?_
  refine (mix_bound hp.le hq.le hs hs₂ hd).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
    linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (topB_fall hu huv.le))]) hq.le)

lemma r_chord {u v p q : ℝ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p)
    (hq : 0 < q) (hs : p+q=1) : r (p*u+q*v) ≤ p*r u + q*r v := by
  have H := (Real.concaveOn_rpow (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).2
    (Set.mem_Ici.mpr hu.le) (Set.mem_Ici.mpr hv.le) hp.le hq.le hs
  simp only [smul_eq_mul] at H
  simp only [r, one_div]
  have hx := Real.rpow_pos_of_pos hu (2/3 : ℝ)
  have hy := Real.rpow_pos_of_pos hv (2/3 : ℝ)
  refine le_trans ?_ (reciprocal_mix hx hy hp.le hq.le hs)
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) H

end PengRow

end

section

open MeasureTheory Finset
namespace PengRow

noncomputable def rowErr (i j : ℕ) (w : ℝ → ℝ) (C : ℝ) : ℝ :=
  let t := (j : ℝ) / i
  err i j (fun z => k z * w z) + (topK t * w t + C * topB t) / 2

lemma step_error (w : ℝ → ℝ) (C : ℝ) (i j : ℕ) (hi : 0 < i)
    (hiw : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (fun t => k t * w t) volume 0 x)
    (hn : ∀ t : ℝ, (j : ℝ)/i ≤ t → 0 ≤ w t)
    (hd : w (((j : ℝ)+1)/i) ≤ w ((j : ℝ)/i))
    (hv : w (((j : ℝ)+1)/i) ≤ C)
    (hc : ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 →
      w (p*((j : ℝ)/i)+q*(((j : ℝ)+1)/i)) ≤
        p*w ((j : ℝ)/i)+q*w (((j : ℝ)+1)/i)) :
    rowErr i (j+1) w C ≤ rowErr i j w C := by
  let u := (j : ℝ)/i
  let v := ((j : ℝ)+1)/i
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  have hu : 0 ≤ u := by unfold u; positivity
  have huv : u < v := div_lt_div_of_pos_right (lt_add_one _) hip
  have hvp := hu.trans_lt huv
  have side : v ≤ 1 ∨ 1 ≤ u := by
    by_cases h : j < i
    · exact Or.inl ((div_le_one hip).mpr (by exact_mod_cast Nat.succ_le_of_lt h : (j : ℝ)+1 ≤ (i : ℝ)))
    exact Or.inr ((le_div_iff₀ hip).mpr (by rw [one_mul]; exact_mod_cast Nat.le_of_not_lt h))
  have iu := hiw u hu
  have iv := hiw v hvp.le
  have iuv := iu.symm.trans iv
  have hh := weighted_segment w hu huv side iuv hn hd hv hc
  have hw := mul_le_mul_of_nonneg_left hh hip.le
  rw [show (i:ℝ) * ((v-u)*(topK u*w u + (topK v*w v + C*(topB u-topB v)))/2) =
    (topK u*w u + (topK v*w v + C*(topB u-topB v)))/2 by
      rw [← mul_div_assoc, ← mul_assoc, show (i:ℝ)*(v-u) = 1 by
        dsimp [u,v]; field_simp; ring, one_mul]] at hw
  unfold rowErr err
  rw [Nat.cast_add, Nat.cast_one, sum_Icc_succ_top (by omega : 1 ≤ j+1), Nat.cast_add,
    Nat.cast_one, ← intervalIntegral.integral_add_adjacent_intervals iu iuv]
  change (i : ℝ) * (_ + _) - (_ + k v * w v) + (topK v*w v + C*topB v)/2 ≤ _
  rw [← topK_eq hvp]
  linarith only [hw]

lemma k_error (i N : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
    err i N k ≤ 5/6 - k ((N : ℝ)/i)/2 := by
  have hw : ∀ j : ℕ, rowErr i j (fun _ => 1) 1 ≤ rowErr i 0 (fun _ => 1) 1 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j h =>
      refine (step_error _ _ i j hi ?_ (by intros; norm_num) le_rfl le_rfl ?_).trans h
      · intro x hx
        simpa using k_int x hx
      · intro p q _ _ hpq
        simp [hpq]
  have hip : (0 : ℝ) < i := by exact_mod_cast hi
  have hN : 1 ≤ (N : ℝ)/i :=
    (le_div_iff₀ hip).mpr (by rw [one_mul]; exact_mod_cast hiN)
  have h := hw N
  have hk : topK 0 = 3/2 := by norm_num [topK, kA_zero, kB]
  have hb : topB 0 = 2/3 := by norm_num [topB,kB]
  have hB : topB ((N:ℝ)/i) = 1/2 := by rw [topB, min_eq_right hN, kB_right le_rfl]; norm_num
  have h₀ : err i 0 k = 0 := by simp [err]
  simp only [rowErr, mul_one, Nat.cast_zero, zero_div, hk, hb, hB, h₀,
    topK_eq (lt_of_lt_of_le zero_lt_one hN)] at h
  linarith only [h]

end PengRow

end

section

open MeasureTheory
namespace PengRow

lemma scale_r_pos {x : ℝ} (hx : 0 < x) : x * r x = x^(1/3 : ℝ) := by
  rw [r, ← div_eq_mul_one_div, eq_comm, eq_div_iff (Real.rpow_pos_of_pos hx _).ne',
      ← Real.rpow_add hx, show (1/3:ℝ)+2/3 = 1 by norm_num, Real.rpow_one]

lemma inv_pow23 {x : ℝ} (hx : 0 < x) : r (1/x) = x^(2/3 : ℝ) := by
  rw [r, Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div_div, div_one]

lemma chord_deficit {t h : ℝ} (ht : 0 < t) (hh : t ≤ h) :
    t/h*(5/6-kA h) ≤ 5/6-kA t := by
  have hp := ht.trans_le hh
  have H := kA_convex.2 (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr le_rfl)
    (show 0 ≤ t/h by positivity) (sub_nonneg.mpr ((div_le_one hp).mpr hh))
    (by ring : t/h+(1-t/h) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hp.ne', kA_zero] at H
  linarith only [H]

lemma deficit48 {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) :
    12/25*h ≤ 5/6-kA h := by
  have ht : (2 : ℝ)^(5/3 : ℝ) ≤ 10/3 := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
      (show (0:ℝ) < 3 by norm_num)).mp
    rw [← Real.rpow_mul (by norm_num), show (5/3:ℝ)*3 = 5 by norm_num,
      Real.rpow_ofNat, Real.rpow_ofNat]
    norm_num
  have hv := one_div_le_one_div_of_le (by positivity) ht
  have hd : 12/25 ≤ 5/6 - kA 1 := by
    rw [kA_formula zero_lt_one, show (1:ℝ) + 1 = 2 by norm_num]
    linarith only [hv]
  have hh := chord_deficit hp hu
  rw [div_one] at hh
  rw [mul_comm (12/25)]
  exact (mul_le_mul_of_nonneg_left hd hp.le).trans hh

lemma first_int {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) :
    (∫ t in (0:ℝ)..h, Q t) ≤
      9/2*h^(1/3 : ℝ) - 3/4*((5/6 - kA h)/h + 1/9) * (h^(1/3 : ℝ)*h) := by
  let C := (5/6 - kA h)/h + 1/9
  have hb : IntervalIntegrable (fun t : ℝ => 3/2 * t^(-(2/3 : ℝ))) volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(2/3 : ℝ))).const_mul _
  have hc : IntervalIntegrable (fun t : ℝ => C * t^(1/3 : ℝ)) volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1/3 : ℝ))).const_mul _
  calc
    _ ≤ (∫ t in (0:ℝ)..h, 3/2 * t^(-(2/3 : ℝ)) - C * t^(1/3 : ℝ)) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hp.le (Q_int h hp.le) (hb.sub hc) ?_
      intro t ht
      have h₀ := ht.1
      have h₁ : k t ≤ 3/2 - C*t := by
        rw [kernel_split h₀]
        dsimp only [C]
        rw [add_mul, show (5/6-kA h)/h*t = t/h*(5/6-kA h) by ring]
        linarith only [chord_deficit h₀ ht.2.le, (kB_loss h₀.le (ht.2.le.trans hu)).1]
      refine (mul_le_mul_of_nonneg_right h₁ (by unfold r; positivity : 0 ≤ r t)).trans ?_
      rw [← scale_r_pos h₀, Real.rpow_neg h₀.le, r, one_div]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_sub hb hc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inl (by norm_num)), show -(2/3:ℝ)+1 = 1/3 by norm_num,
        Real.rpow_add_one hp.ne', Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (1/3:ℝ)+1 ≠ 0)]
      unfold C
      ring

lemma first_cell {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) :
    (∫ t in (0:ℝ)..h, Q t) - h*Q h/2 ≤
      h*(15/4*r h - 3/25*h^(1/3 : ℝ)) := by
  rw [Q, kernel_split hp, mul_comm _ (r h), ← mul_assoc h (r h), scale_r_pos hp]
  refine (sub_le_sub (first_int hp hu) le_rfl).trans ?_
  rw [mul_sub h, mul_left_comm h (15/4), scale_r_pos hp]
  have ht := Real.rpow_pos_of_pos hp (1/3 : ℝ)
  have e : 3/4*((5/6-kA h)/h + 1/9)*(h^(1/3 : ℝ)*h) =
      3/4*(5/6-kA h + h/9)*h^(1/3 : ℝ) := by field_simp
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right (deficit48 hp hu) ht.le,
    mul_le_mul_of_nonneg_right (kB_loss hp.le hu).2 ht.le]

end PengRow

end

section

open Finset MeasureTheory
namespace PengRow

lemma r_two_thirds : r 2 ≤ 2/3 := by
  have h : 3/2 ≤ (2 : ℝ)^(2/3 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
      (show (0:ℝ) < 3 by norm_num)).mp
    rw [← Real.rpow_mul (by norm_num), show (2/3:ℝ)*3 = 2 by norm_num,
      Real.rpow_ofNat, Real.rpow_ofNat]
    norm_num
  unfold r
  exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

lemma q_desc (i N : ℕ) (hi : 0 < i) (hN : 1 ≤ N) :
    let C := 2/3 * (i : ℝ) ^ (2/3 : ℝ)
    rowErr i N r C ≤ rowErr i 1 r C := by
  have hip : 0 < (i:ℝ) := by exact_mod_cast hi
  dsimp only
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let u := (n : ℝ)/i
    let v := ((n:ℝ)+1)/i
    have h₀ : 0 < u := div_pos (zero_lt_one.trans_le hu) hip
    have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hip.le
    have hr : ∀ x : ℝ, 0 < x → x ≤ v → r v ≤ r x := by
      intro x hx hxv
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _)
        (Real.rpow_le_rpow hx.le hxv (by norm_num))
    refine (step_error _ _ i n hi Q_int ?_ (hr u h₀ huv) ?_
      (fun _ _ hp hq hs => r_chord h₀ (h₀.trans_le huv) hp hq hs)).trans ih
    · intro t ht
      have := h₀.trans_le ht
      unfold r
      positivity
    · refine (hr (2/i) (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hip.le)).trans ?_
      have he : r (2/i) = r 2 * (i:ℝ)^(2/3 : ℝ) := by
        rw [r, Real.div_rpow (by norm_num) hip.le, r, one_div_div]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right r_two_thirds (by positivity)

lemma q_error (i N : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
    let x := (N : ℝ) / i
    err i N Q ≤ (15/4+1/18)*(i : ℝ)^(2/3 : ℝ) - 3/(25*(i : ℝ)^(1/3 : ℝ)) - Q x/2 := by
  let x := (N:ℝ) / i
  let h := 1/(i:ℝ)
  let a := (i:ℝ)^(2/3 : ℝ)
  have hi₁ : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from hi)
  have hip := zero_lt_one.trans_le hi₁
  have hp : 0 < h := by unfold h; positivity
  have hu : h ≤ 1 := (div_le_one hip).mpr hi₁
  have hx : 1 ≤ x := (le_div_iff₀ hip).mpr (by rw [one_mul]; exact_mod_cast hiN)
  have hx₀ := zero_lt_one.trans_le hx
  have hb : topB x = 1/2 := by rw [topB, min_eq_right hx, kB_right le_rfl]; norm_num
  have hc : topB h ≤ 2/3 := by
    rw [topB, min_eq_left hu]
    linarith only [(kB_loss hp.le hu).1,hp]
  have eh : (i:ℝ)*h = 1 := by unfold h; field_simp
  have ee : err i 1 Q = (i:ℝ)*(∫ t in (0:ℝ)..h, Q t) - Q h := by
    simp [err,h]
  have ef := mul_le_mul_of_nonneg_left (first_cell hp hu) hip.le
  rw [mul_sub, ← mul_div_assoc, ← mul_assoc (i:ℝ) h, eh, one_mul, ← mul_assoc (i:ℝ) h, eh, one_mul,
    show r h = a from inv_pow23 hip, show h^(1/3 : ℝ) = 1/(i:ℝ)^(1/3 : ℝ) by
      unfold h; rw [Real.div_rpow zero_le_one hip.le, Real.one_rpow]] at ef
  have hw := q_desc i N hi (hi.trans_le hiN)
  simp only [rowErr, Nat.cast_one] at hw
  change err i N Q + (topK x*r x+2/3*a*topB x)/2 ≤
    err i 1 Q + (topK h*r h+2/3*a*topB h)/2 at hw
  rw [hb, ee, topK_eq hx₀, topK_eq hp,
    show k x*r x = Q x from rfl, show k h*r h = Q h from rfl] at hw
  change err i N Q ≤ (15/4+1/18)*a - 3/(25*(i : ℝ)^(1/3 : ℝ)) - Q x/2
  rw [show 3/(25*(i : ℝ)^(1/3 : ℝ)) = 3/25*(1/(i:ℝ)^(1/3 : ℝ)) by ring]
  have ha : 0 ≤ a := by unfold a; positivity
  linarith only [ef, hw, mul_le_mul_of_nonneg_left hc ha]

end PengRow

end

-- Estimates for the two sums with reciprocal argument.
section

open Finset MeasureTheory

namespace PengRow

private lemma rev_rpow {t : ℝ} (ht : 0 ≤ t) : r t = t^(-(2/3 : ℝ)) := by
  rw [r, Real.rpow_neg ht, one_div]

private lemma rev_root_r {t : ℝ} (ht : 0 ≤ t) : r t = 1 / (t^(1/3 : ℝ))^2 := by
  rw [← Real.rpow_mul_natCast ht, show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num, r]

lemma r_trap {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ t in u..v, r t) ≤ (v-u)*(r u + r v)/2 := by
  have hv := hu.trans_le huv
  have he : Set.EqOn r (fun t : ℝ => t^(-(2/3 : ℝ))) (Set.Ioo u v) :=
    fun _ ht => rev_rpow (hu.trans ht.1).le
  rw [intervalIntegral.integral_congr_Ioo_of_le huv he,
    integral_rpow (Or.inl (by norm_num)), show -(2/3 : ℝ) + 1 = 1/3 by norm_num,
    rev_root_r hu.le, rev_root_r hv.le]
  let a := u^(1/3 : ℝ)
  let b := v^(1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hb : 0 < b := Real.rpow_pos_of_pos hv _
  have hab : a ≤ b := Real.rpow_le_rpow hu.le huv (by norm_num)
  have h : (b-a)/(1/3) ≤ (b^3-a^3)*(1/a^2+1/b^2)/2 := by
    have h₀ := mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) 3)
      (show 0 ≤ a^2+3*a*b+b^2 by positivity)
    field_simp
    linarith only [h₀]
  rw [show a^3 = u from root_three hu.le, show b^3 = v from root_three hv.le] at h
  exact h

-- Both reversed factors are powers times this decreasing multiplier.
private noncomputable def revN (t : ℝ) : ℝ :=
  1 - (t/(1+t))^(5/3 : ℝ)/2 - (max (1-1/t) 0)^(4/3 : ℝ)/2

private lemma revN_k {t : ℝ} (ht : 0 < t) : k (1/t) = t * revN t := by
  have h : 0 < 1+t := by positivity
  have e : 1+1/t = (1+t)/t := by field_simp; ring
  rw [k, e, Real.div_rpow h.le ht.le, one_div_div, ← Real.div_rpow ht.le h.le, revN]
  field_simp

private lemma revN_bounds {t : ℝ} (ht : 0 < t) : 0 ≤ revN t ∧ revN t ≤ 1 := by
  have hu : t/(1+t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
  have hv : max (1-1/t) 0 ≤ 1 := max_le (sub_le_self _ (by positivity)) zero_le_one
  have hu₀ : 0 ≤ t/(1+t) := by positivity
  have hv₀ : 0 ≤ max (1-1/t) 0 := le_max_right _ _
  unfold revN
  constructor
  · linarith only [Real.rpow_le_one hu₀ hu (by norm_num : (0 : ℝ) ≤ 5/3),
      Real.rpow_le_one hv₀ hv (by norm_num : (0 : ℝ) ≤ 4/3)]
  · linarith only [Real.rpow_nonneg hu₀ (5/3 : ℝ), Real.rpow_nonneg hv₀ (4/3 : ℝ)]

private lemma revN_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : revN v ≤ revN u := by
  have hv := hu.trans_le huv
  have hf : u/(1+u) ≤ v/(1+v) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [huv]
  have hm := max_le_max (sub_le_sub (le_refl (1 : ℝ)) (one_div_le_one_div_of_le hu huv))
    (le_refl (0 : ℝ))
  unfold revN
  linarith only [Real.rpow_le_rpow (by positivity) hf (by norm_num : (0 : ℝ) ≤ 5/3),
    Real.rpow_le_rpow (le_max_right _ _) hm (by norm_num : (0 : ℝ) ≤ 4/3)]

private lemma rev_P {t : ℝ} (ht : 0 < t) : P t = t^(-(1/3 : ℝ)) * revN t := by
  rw [P, rev_rpow ht.le, revN_k ht, ← mul_assoc, ← Real.rpow_mul_natCast ht.le,
    ← Real.rpow_add_one ht.ne',
    show -(2/3 : ℝ) * (↑(2 : ℕ) : ℝ) + 1 = -(1/3 : ℝ) by norm_num]

private lemma rev_g {t : ℝ} (ht : 0 < t) : g t = t^(1/3 : ℝ) * revN t := by
  rw [g, revN_k ht, rev_rpow ht.le, mul_right_comm, mul_comm t (_ ^ _),
    ← Real.rpow_add_one ht.ne', show -(2/3 : ℝ) + 1 = 1/3 by norm_num]

private lemma rev_dominated {f : ℝ → ℝ} {q : ℝ} (hq : -1 < q) (hm : Measurable f)
    (he : ∀ {t : ℝ}, 0 < t → f t = t^q * revN t) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable f volume 0 x := by
  refine (intervalIntegral.intervalIntegrable_rpow' hq).mono_fun' hm.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hx]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := x))] with t ht
  have ht₀ : 0 < t := ht.1
  have hp := Real.rpow_nonneg ht₀.le q
  obtain ⟨h₀, h₁⟩ := revN_bounds ht₀
  change ‖f t‖ ≤ t^q
  rw [he ht₀, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp h₀)]
  exact mul_le_of_le_one_right hp h₁

lemma P_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable P volume 0 x := by
  refine rev_dominated (q := -(1/3 : ℝ)) (by norm_num) ?_ rev_P hx
  unfold P r k
  fun_prop

lemma g_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable g volume 0 x := by
  refine rev_dominated (q := 1/3) (by norm_num) ?_ rev_g hx
  unfold g r k
  fun_prop

private lemma rev_P_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : P v ≤ P u := by
  have hv := hu.trans_le huv
  rw [rev_P hu, rev_P hv]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu huv (by norm_num))
    (revN_anti hu huv) (revN_bounds hv).1 (Real.rpow_nonneg hu.le _)

private lemma rev_small {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    g t = t^(1/3 : ℝ) - t^2/(2*(1+t)^(5/3 : ℝ)) := by
  rw [g, kflip_small ht ht₁, split_five (by positivity : 0 < 1+t), r]
  field_simp

private lemma rev_five {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
    3*(v^(1/3 : ℝ))^5 ≤ (1+v)^(5/3 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, pow_right_comm (v^(1/3 : ℝ)), root_three hv.le,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+v),
    show (5/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 5 by norm_num, Real.rpow_ofNat]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*v)
    (by linarith only [hv₁] : 2*v ≤ 1+v) 5
  linarith only [h, pow_nonneg hv.le 5]

private lemma rev_g_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv₁ : v ≤ 1) :
    g u ≤ g v := by
  have hv := hu.trans_le huv
  let a := u^(1/3 : ℝ)
  let b := v^(1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hb : 0 < b := Real.rpow_pos_of_pos hv _
  have hab : a ≤ b := Real.rpow_le_rpow hu.le huv (by norm_num)
  have hd : 3*b^5 ≤ (1+v)^(5/3 : ℝ) := rev_five hv hv₁
  have hs : v^2-u^2 ≤ 6*(b-a)*b^5 := by
    have h : (b^3)^2-(a^3)^2 ≤ 6*(b-a)*b^5 := by
      linarith only [mul_nonneg (sq_nonneg (b-a))
        (show 0 ≤ a^4 + 2*a^3*b + 3*a^2*b^2 + 4*a*b^3 + 5*b^4 by positivity)]
    rw [show a^3 = u from root_three hu.le, show b^3 = v from root_three hv.le] at h
    exact h
  have he : v^2/(2*(1+v)^(5/3 : ℝ)) - u^2/(2*(1+v)^(5/3 : ℝ)) ≤ b-a := by
    rw [← sub_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hs, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hab)]
  have hf : u^2/(2*(1+v)^(5/3 : ℝ)) ≤ u^2/(2*(1+u)^(5/3 : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (add_le_add le_rfl huv) (by norm_num)) (by norm_num))
  rw [rev_small hu (huv.trans hv₁), rev_small hv hv₁]
  dsimp only [a, b] at he
  linarith only [he, hf]

private lemma rev_err_step {f : ℝ → ℝ} (hf : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable f volume 0 x)
    (i n : ℕ) :
    err i (n+1) f = err i n f +
      ((i : ℝ) * (∫ t in ((n : ℝ)/i)..(((n+1 : ℕ) : ℝ)/i), f t) -
        f (((n+1 : ℕ) : ℝ)/i)) := by
  have hu := hf ((n : ℝ)/i) (by positivity)
  have hv := hf (((n+1 : ℕ) : ℝ)/i) (by positivity)
  rw [err, err, ← intervalIntegral.integral_add_adjacent_intervals hu (hu.symm.trans hv),
    sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  ring

private lemma rev_width (i n : ℕ) (hi : 0 < i) :
    (n : ℝ)/i ≤ ((n+1 : ℕ) : ℝ)/i ∧
    (i : ℝ) * (((n+1 : ℕ) : ℝ)/i - (n : ℝ)/i) = 1 := by
  have hp : 0 < (i : ℝ) := by exact_mod_cast hi
  rw [Nat.cast_succ]
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le
  · rw [← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']

private lemma rev_rect {u v D C : ℝ} {f : ℝ → ℝ} (huv : u ≤ v) (hD : 0 ≤ D)
    (hw : D*(v-u) = 1) (hf : IntervalIntegrable f volume u v)
    (h : ∀ t ∈ Set.Ioo u v, f t ≤ C) : D*(∫ t in u..v, f t) ≤ C := by
  have he : (∫ t in u..v, f t) ≤ ∫ _t in u..v, C :=
    intervalIntegral.integral_mono_on_of_le_Ioo huv hf intervalIntegrable_const h
  have hb := mul_le_mul_of_nonneg_left he hD
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, hw, one_mul] at hb
  exact hb

private lemma rev_first_P {D : ℝ} (hD : 0 < D) :
    D*(∫ t in (0 : ℝ)..(1/D), P t) ≤ 3*D^(1/3 : ℝ)/2 := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo
    (by positivity : (0 : ℝ) ≤ 1/D) (P_int _ (by positivity))
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/3 : ℝ)))
    (fun t ht => by
      rw [rev_P ht.1]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (revN_bounds ht.1).2)
  rw [integral_rpow (Or.inl (by norm_num)), show -(1/3 : ℝ)+1 = 2/3 by norm_num,
    Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), sub_zero,
    Real.div_rpow (by norm_num) hD.le, Real.one_rpow] at h
  have hs : D * (1/D^(2/3 : ℝ)) = D^(1/3 : ℝ) := by
    calc
      _ = D^((1 : ℝ)-2/3) := by rw [Real.rpow_sub hD, Real.rpow_one, ← div_eq_mul_one_div]
      _ = _ := by norm_num
  linarith only [mul_le_mul_of_nonneg_left h hD.le, hs]

private lemma rev_err_P (i N : ℕ) (hi : 0 < i) (hN : 1 ≤ N) :
    err i N P ≤ 3*(i : ℝ)^(1/3 : ℝ)/2 - P ((N : ℝ)/i) := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  induction N, hN using Nat.le_induction with
  | base =>
    rw [err, Icc_self, sum_singleton, Nat.cast_one]
    exact sub_le_sub (rev_first_P hip) le_rfl
  | succ n hn ih =>
    have hu : 0 < (n : ℝ)/i := by positivity
    obtain ⟨huv, hw⟩ := rev_width i n hi
    have hf := (P_int _ hu.le).symm.trans (P_int _ (hu.le.trans huv))
    have he := rev_rect huv hip.le hw hf
      (C := P ((n : ℝ)/i)) (fun _ ht => rev_P_anti hu ht.1.le)
    rw [rev_err_step P_int]
    linarith only [ih, he]

private lemma rev_tail (hk : AntitoneOn k (Set.Ioi 0))
    (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2)
    {u v D : ℝ} (hu : 0 < u) (huv : u ≤ v) (hD : 0 ≤ D) (hw : D*(v-u) = 1) :
    D*(∫ t in u..v, g t) - g v ≤ 3*(r u-r v)/4 := by
  have hv := hu.trans_le huv
  obtain ⟨h₀, h₁⟩ := hbound (1/v) (by positivity)
  have hr : IntervalIntegrable r volume u v := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := u) (b := v)
      (by norm_num : (-1 : ℝ) < -(2/3 : ℝ))).congr
    rw [Set.uIoc_of_le huv]
    exact fun _ ht => (rev_rpow (hu.trans ht.1).le).symm
  have hg := (g_int _ hu.le).symm.trans (g_int _ hv.le)
  have he : (∫ t in u..v, g t) ≤ ∫ t in u..v, k (1/v)*r t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo huv hg (hr.const_mul _) ?_
    intro t ht
    have ht₀ := hu.trans ht.1
    have hk' : k (1/t) ≤ k (1/v) :=
      hk (one_div_pos.mpr hv) (one_div_pos.mpr ht₀) (one_div_le_one_div_of_le ht₀ ht.2.le)
    exact mul_le_mul_of_nonneg_right hk' (by unfold r; positivity)
  rw [intervalIntegral.integral_const_mul] at he
  have hr' : r v ≤ r u := by
    rw [rev_rpow hu.le, rev_rpow hv.le]
    exact Real.rpow_le_rpow_of_nonpos hu huv (by norm_num)
  calc
    _ ≤ D*(k (1/v)*((v-u)*(r u+r v)/2)) - g v :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left (r_trap hu huv) h₀)) hD) le_rfl
    _ = D*(v-u)*(k (1/v)*(r u+r v)/2) - g v := by ring
    _ ≤ _ := by
      rw [hw, one_mul, g]
      linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hr')]

private lemma rev_err_g (hk : AntitoneOn k (Set.Ioi 0))
    (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2)
    (i N : ℕ) (hi : 0 < i) :
    err i N g ≤ 3*(1-r (max 1 ((N : ℝ)/i)))/4 := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  induction N with
  | zero => simp [err, r]
  | succ n ih =>
    let u := (n : ℝ)/i
    let v := ((n+1 : ℕ) : ℝ)/i
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have huv : u ≤ v := (rev_width i n hi).1
    have hw : (i : ℝ)*(v-u) = 1 := (rev_width i n hi).2
    rw [rev_err_step g_int]
    change err i n g + ((i : ℝ)*(∫ t in u..v, g t) - g v) ≤ 3*(1-r (max 1 v))/4
    change err i n g ≤ 3*(1-r (max 1 u))/4 at ih
    rcases lt_or_ge n i with hn | hn
    · have hv₁ : v ≤ 1 := (div_le_one hip).mpr (by exact_mod_cast Nat.succ_le_of_lt hn)
      have hf := (g_int _ hu).symm.trans (g_int _ (hu.trans huv))
      have he := rev_rect huv hip.le hw hf (C := g v)
        (fun _ ht => rev_g_mono (hu.trans_lt ht.1) ht.2.le hv₁)
      rw [max_eq_left (huv.trans hv₁)] at ih
      rw [max_eq_left hv₁]
      linarith only [ih, he]
    · have hu₁ : 1 ≤ u := (one_le_div hip).mpr (by exact_mod_cast hn)
      have he := rev_tail hk hbound (zero_lt_one.trans_le hu₁) huv hip.le hw
      rw [max_eq_right hu₁] at ih
      rw [max_eq_right (hu₁.trans huv)]
      linarith only [ih, he]

lemma reverse_errors (hk : AntitoneOn k (Set.Ioi 0))
    (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2)
    (i N : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
    let x := (N : ℝ) / i
    err i N P ≤ 3*(i : ℝ)^(1/3 : ℝ)/2 - P x ∧ err i N g ≤ 3*(1-r x)/4 := by
  intro x
  have hx : 1 ≤ x := (one_le_div (by positivity : 0 < (i : ℝ))).mpr (by exact_mod_cast hiN)
  refine ⟨rev_err_P i N hi (hi.trans_le hiN), ?_⟩
  have h := rev_err_g hk hbound i N hi
  rw [max_eq_right hx] at h
  exact h

end PengRow

end

-- Midpoint bounds for the subtracted terms and the singular cells.
section

namespace PengRow

open Finset MeasureTheory intervalIntegral

private lemma neg_r_int (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable r volume 0 x := by
  refine (intervalIntegrable_rpow' (a := 0) (b := x)
    (by norm_num : -1 < -(2/3 : ℝ))).congr_uIoo ?_
  rw [Set.uIoo_of_le hx]
  intro t ht
  simp only [r, Real.rpow_neg ht.1.le, one_div]

private lemma neg_r_cont {s : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f s)
    (hp : ∀ t ∈ s, 0 < f t) : ContinuousOn (fun t => r (f t)) s := by
  unfold r
  refine continuousOn_const.div (hf.rpow_const (fun _ _ => Or.inr (by norm_num))) ?_
  intro t ht
  exact (Real.rpow_pos_of_pos (hp t ht) _).ne'

private lemma neg_U_cont (x : ℝ) (hx : 0 ≤ x) : ContinuousOn U (Set.uIcc 0 x) := by
  rw [Set.uIcc_of_le hx]
  exact neg_r_cont (continuousOn_const.add continuousOn_id)
    (fun t ht => add_pos_of_pos_of_nonneg zero_lt_one ht.1)

lemma U_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable U volume 0 x :=
  (neg_U_cont x hx).intervalIntegrable

lemma L_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable L volume 0 x :=
  (neg_r_int x hx).mul_continuousOn (neg_U_cont x hx)

lemma V_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable V volume 0 x := by
  have h1 : IntervalIntegrable (fun t => r (1-t)) volume 0 1 := by
    simpa using ((neg_r_int 1 zero_le_one).comp_sub_left 1).symm
  have h2 : IntervalIntegrable V volume 0 1 := by
    apply h1.congr_uIoo
    rw [Set.uIoo_of_le zero_le_one]
    intro t ht
    rw [V, abs_of_pos (sub_pos.mpr ht.2)]
  rcases le_total x 1 with h | h
  · exact h2.mono_set (by rw [Set.uIcc_of_le hx, Set.uIcc_of_le zero_le_one]
                          exact Set.Icc_subset_Icc le_rfl h)
  have h3 : IntervalIntegrable (fun t => r (t-1)) volume 1 x := by
    simpa using (neg_r_int (x-1) (sub_nonneg.mpr h)).comp_sub_right 1
  refine h2.trans (h3.congr_uIoo ?_)
  rw [Set.uIoo_of_le h]
  intro t ht
  rw [V, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]

lemma R_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable R volume 0 x := by
  have h : IntervalIntegrable R volume 0 (1/2) := by
    refine (neg_r_int _ (by norm_num)).mul_continuousOn (g := V) ?_
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    apply neg_r_cont (continuousOn_const.sub continuousOn_id).abs
    intro t ht
    change 0 < |(1:ℝ)-t|
    exact abs_pos.mpr (by linarith [ht.2])
  rcases le_total x (1/2) with h' | h'
  · apply h.mono_set
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact Set.Icc_subset_Icc le_rfl h'
  refine h.trans (((V_int _ (by norm_num : (0:ℝ) ≤ 1/2)).symm.trans
    (V_int x hx)).continuousOn_mul (g := r) ?_)
  rw [Set.uIcc_of_le h']
  exact neg_r_cont continuousOn_id (fun t ht => lt_of_lt_of_le (by norm_num) ht.1)

private lemma neg_r_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r t :=
  div_nonneg zero_le_one (Real.rpow_nonneg ht _)

private lemma neg_r_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : r b ≤ r a :=
  one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha _)
    (Real.rpow_le_rpow ha.le hab (by norm_num))

private lemma neg_r_prod {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : a+b = 2*c) :
    r c ^ 2 ≤ r a * r b := by
  have hc : 0 < c := by linarith
  have h := neg_r_anti (mul_pos ha hb) (show a*b ≤ c*c from by
    rw [show c = (a+b)/2 by linarith]
    nlinarith [sq_nonneg (a-b)])
  rw [r, r, Real.mul_rpow hc.le hc.le, Real.mul_rpow ha.le hb.le] at h
  simpa only [r, sq, one_div, mul_inv] using h

private lemma neg_r_pair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : a+b = 2*c) :
    2*r c ≤ r a + r b := by
  nlinarith [neg_r_prod ha hb hm, sq_nonneg (r a - r b), neg_r_nn ha.le, neg_r_nn hb.le]

private lemma neg_product_pair {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : a+b = 2*c) (hu : 0 < u) (hv : 0 < v) (hn : u+v = 2*w) :
    2*(r c * r w) ≤ r a * r u + r b * r v := by
  have h := mul_le_mul (neg_r_prod ha hb hm) (neg_r_prod hu hv hn)
    (sq_nonneg _) (mul_nonneg (neg_r_nn ha.le) (neg_r_nn hb.le))
  have he : (r c * r w)^2 ≤ (r a * r u) * (r b * r v) := by
    rw [mul_pow, mul_mul_mul_comm (r a)]
    exact h
  nlinarith only [he, sq_nonneg (r a * r u - r b * r v),
    mul_nonneg (neg_r_nn ha.le) (neg_r_nn hu.le),
    mul_nonneg (neg_r_nn hb.le) (neg_r_nn hv.le)]

/-- Integrating the inequality for a reflected pair gives a midpoint bound. -/
private lemma neg_cell {f : ℝ → ℝ} {i : ℕ} {d c : ℝ}
    (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1)
    (h : IntervalIntegrable f volume (c-d) (c+d))
    (hm : ∀ a b : ℝ, c-d ≤ a → c-d ≤ b → a ≤ c+d → b ≤ c+d → a+b = 2*c →
      2*f c ≤ f a + f b) :
    f c ≤ i * ∫ t in (c-d)..(c+d), f t := by
  have h₁ : 2*c-(c-d) = c+d := by ring
  have h₂ : 2*c-(c+d) = c-d := by ring
  have hr := h.comp_sub_left (2*c)
  rw [h₁, h₂] at hr
  have hle := intervalIntegral.integral_mono_on (show c-d ≤ c+d by linarith)
    (intervalIntegrable_const (c := 2*f c)) (h.add hr.symm)
    (fun t ht => hm t (2*c-t) ht.1 (by linarith [ht.2]) ht.2 (by linarith [ht.1]) (by ring))
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add h hr.symm,
    intervalIntegral.integral_comp_sub_left, h₁, h₂] at hle
  have hi : 0 ≤ (i : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hle hi, congrArg (fun z => z * f c) he]

private lemma neg_grid {i : ℕ} (N : ℕ) (hi : 0 < i) {d : ℝ}
    (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable f volume 0 x)
    (w : ℕ → ℝ)
    (hw : ∀ j : ℕ, 0 < j → f ((j : ℝ)/i) + w j ≤
      i * ∫ t in ((j : ℝ)/i-d)..((j : ℝ)/i+d), f t) :
    i * (∫ t in (0 : ℝ)..d, f t) + ∑ j ∈ Icc 1 N, w j -
      i * (∫ t in ((N : ℝ)/i)..((N : ℝ)/i+d), f t) ≤ err i N f := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have he' : 1/(i : ℝ) = 2*d := (div_eq_iff hi'.ne').mpr (by linarith)
  have hdd (n : ℕ) : 0 ≤ (n : ℝ)/i+d := by positivity
  have hs (n : ℕ) :
      (∑ j ∈ Icc 1 n, (f ((j : ℝ)/i) + w j)) ≤
        i * ∫ t in d..((n : ℝ)/i+d), f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hw (n+1) (Nat.succ_pos n)
      have hcell : ((↑(n+1 : ℕ) : ℝ)/i-d) = (n : ℝ)/i+d := by
        rw [Nat.cast_add, Nat.cast_one, add_div, he']
        ring
      rw [hcell] at hstep
      rw [Finset.sum_Icc_succ_top (by omega)]
      refine (add_le_add ih hstep).trans_eq ?_
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
        ((hf d hd.le).symm.trans (hf _ (hdd n)))
        ((hf _ (hdd n)).symm.trans (hf _ (hdd (n+1))))]
  have H := hs N
  rw [sum_add_distrib] at H
  have ha := intervalIntegral.integral_add_adjacent_intervals (hf d hd.le)
    ((hf d hd.le).symm.trans (hf _ (hdd N)))
  have hx := hf ((N : ℝ)/i) (by positivity)
  have hb := intervalIntegral.integral_add_adjacent_intervals hx (hx.symm.trans (hf _ (hdd N)))
  unfold err
  linarith only [H, congrArg (fun z => (i : ℝ) * z) ha, congrArg (fun z => (i : ℝ) * z) hb]

private lemma neg_grid_regular {i : ℕ} (N : ℕ) (hi : 0 < i) {d : ℝ}
    (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable f volume 0 x)
    (hm : ∀ a b c : ℝ, 0 < a → 0 < b → a+b = 2*c → 2*f c ≤ f a + f b) :
    i * (∫ t in (0 : ℝ)..d, f t) -
      i * (∫ t in ((N : ℝ)/i)..((N : ℝ)/i+d), f t) ≤ err i N f := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have h : ∀ j : ℕ, 0 < j → f ((j : ℝ)/i) + 0 ≤
      i * ∫ t in ((j : ℝ)/i-d)..((j : ℝ)/i+d), f t := by
    intro j hj
    have hpos : 0 < (j : ℝ)/i-d := by
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [sub_pos, lt_div_iff₀ hi']
      linarith
    rw [add_zero]
    apply neg_cell hd he ((hf _ hpos.le).symm.trans (hf _ (by positivity)))
    intro a b ha hb _ _ hab
    exact hm a b _ (lt_of_lt_of_le hpos ha) (lt_of_lt_of_le hpos hb) hab
  simpa using neg_grid N hi hd he hf (fun _ => 0) h

/-- The sample at one vanishes. Retain the whole integral over its cell. -/
private lemma neg_grid_except {i N : ℕ} (hi : 0 < i) (hiN : i ≤ N) {d : ℝ}
    (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable f volume 0 x)
    (hf1 : f 1 = 0)
    (hm : ∀ a b c : ℝ, 0 < a → 0 < b → a+b = 2*c →
      (a < 1 ∧ b < 1 ∨ 1 < a ∧ 1 < b) → 2*f c ≤ f a + f b) :
    i * (∫ t in (0 : ℝ)..d, f t) + i * (∫ t in (1-d)..(1+d), f t) -
      i * (∫ t in ((N : ℝ)/i)..((N : ℝ)/i+d), f t) ≤ err i N f := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  let w := fun j : ℕ => if j = i then (i : ℝ) * (∫ t in (1-d)..(1+d), f t) else 0
  have h : ∀ j : ℕ, 0 < j → f ((j : ℝ)/i) + w j ≤
      i * ∫ t in ((j : ℝ)/i-d)..((j : ℝ)/i+d), f t := by
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [w, div_self hi'.ne', hf1]
    have hpos : 0 < (j : ℝ)/i-d := by
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [sub_pos, lt_div_iff₀ hi']
      linarith
    rw [show w j = 0 by simp [w, hji], add_zero]
    apply neg_cell hd he ((hf _ hpos.le).symm.trans (hf _ (by positivity)))
    intro a b ha hb ha' hb' hab
    refine hm a b _ (lt_of_lt_of_le hpos ha) (lt_of_lt_of_le hpos hb) hab ?_
    rcases lt_or_gt_of_ne hji with hjl | hjg
    · have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hjl
      have hlt : (j : ℝ)/i+d < 1 := by
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ hi']
        linarith
      exact Or.inl ⟨lt_of_le_of_lt ha' hlt, lt_of_le_of_lt hb' hlt⟩
    · have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hjg
      have hgt : 1 < (j : ℝ)/i-d := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hi']
        linarith
      exact Or.inr ⟨lt_of_lt_of_le hgt ha, lt_of_lt_of_le hgt hb⟩
  have hw := neg_grid N hi hd he hf w h
  have him : i ∈ Icc 1 N := Finset.mem_Icc.mpr ⟨hi, hiN⟩
  simpa [w, him] using hw

private lemma neg_side {a b c : ℝ} (hm : a+b = 2*c)
    (h : a < 1 ∧ b < 1 ∨ 1 < a ∧ 1 < b) :
    0 < |1-a| ∧ 0 < |1-b| ∧ |1-a|+|1-b| = 2*|1-c| := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hc : c < 1 := by linarith
    rw [abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hb),
      abs_of_pos (sub_pos.mpr hc)]
    exact ⟨sub_pos.mpr ha, sub_pos.mpr hb, by linarith⟩
  · have hc : 1 < c := by linarith
    rw [abs_of_neg (sub_neg.mpr ha), abs_of_neg (sub_neg.mpr hb),
      abs_of_neg (sub_neg.mpr hc)]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma neg_first {i : ℕ} {d y : ℝ} (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 d)
    (hy : ∀ t : ℝ, 0 < t → t < d → y ≤ f t) :
    y/2 ≤ i * ∫ t in (0 : ℝ)..d, f t := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hd.le (intervalIntegrable_const (c := y)) hf
    (fun t ht => hy t ht.1 ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i : (0:ℝ) ≤ i),
    congrArg (fun z => z*y) he]

private lemma neg_tail {i : ℕ} {d x : ℝ} (hd : 0 < d) (he : (i : ℝ) * (2*d) = 1)
    {f : ℝ → ℝ} (hf : ∀ z : ℝ, 0 ≤ z → IntervalIntegrable f volume 0 z)
    (hx : 0 < x) (hy : ∀ t : ℝ, x ≤ t → f t ≤ f x) :
    i * (∫ t in x..(x+d), f t) ≤ f x/2 := by
  have hi := (hf x hx.le).symm.trans (hf (x+d) (by positivity))
  have h := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd.le) hi
    (intervalIntegrable_const (c := f x)) (fun t ht => hy t ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i : (0:ℝ) ≤ i),
    congrArg (fun z => z*f x) he]

private lemma neg_half {i : ℕ} (hi : 0 < i) {d : ℝ} (hd : 0 < d)
    (he : (i : ℝ) * (2*d) = 1) :
    2.38 * (i : ℝ) ^ (2/3 : ℝ) ≤ i * ∫ t in (0 : ℝ)..d, r t := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hInt : (∫ t in (0 : ℝ)..d, r t) = 3 * d^(1/3 : ℝ) := by
    have hc : (∫ t in (0 : ℝ)..d, r t) = ∫ t in (0 : ℝ)..d, t^(-(2/3 : ℝ)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hd.le
      intro t ht
      simp only [r, Real.rpow_neg ht.1.le, one_div]
    rw [hc, integral_rpow (Or.inl (by norm_num : -1 < -(2/3 : ℝ))),
      show -(2/3 : ℝ) + 1 = 1/3 by norm_num,
      Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0)]
    ring
  have hh : (2.38 : ℝ) ≤ 3*((i : ℝ)*d)^(1/3 : ℝ) := by
    rw [show (i : ℝ)*d = 1/2 by linarith]
    by_contra! hlt
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2 : ℝ)^(1/3 : ℝ))
      (show (1/2 : ℝ)^(1/3 : ℝ) ≤ 2.38/3 by linarith) 3
    rw [root_three (by norm_num : (0 : ℝ) ≤ 1/2)] at hp
    norm_num at hp
  have hc : (i : ℝ)^(2/3 : ℝ)*(i : ℝ)^(1/3 : ℝ) = i := by
    rw [← Real.rpow_add hi', show (2/3 : ℝ) + 1/3 = 1 by norm_num, Real.rpow_one]
  rw [Real.mul_rpow hi'.le hd.le] at hh
  rw [hInt]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (i : ℝ)^(2/3 : ℝ)),
    congrArg (fun z => z*d^(1/3 : ℝ)) hc]

private lemma neg_V_ge {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 1 ≤ V t := by
  rw [V, abs_of_pos (sub_pos.mpr ht')]
  have h := neg_r_anti (sub_pos.mpr ht') (show 1-t ≤ 1 by linarith)
  simpa [r] using h

/-- Pair the initial half-cells of L and R before estimating their integrals. -/
private lemma neg_pair_first {i : ℕ} {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    2*(i * ∫ t in (0 : ℝ)..d, r t) ≤
      i * (∫ t in (0 : ℝ)..d, L t) + i * (∫ t in (0 : ℝ)..d, R t) := by
  have hr := neg_r_int d hd.le
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hd.le (hr.add hr)
    ((L_int d hd.le).add (R_int d hd.le)) (fun t ht => by
      have ht' : t < 1 := lt_trans ht.2 hd'
      have h1 := neg_r_pair (show 0 < 1+t by linarith [ht.1]) (sub_pos.mpr ht')
        (show 1+t+(1-t) = 2*1 by ring)
      rw [show r 1 = 1 by simp [r]] at h1
      rw [L, R, U, V, abs_of_pos (sub_pos.mpr ht')]
      linarith only [mul_le_mul_of_nonneg_left h1 (neg_r_nn ht.1.le)])
  rw [intervalIntegral.integral_add hr hr, intervalIntegral.integral_add (L_int d hd.le) (R_int d hd.le)] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

private lemma neg_R_first {i : ℕ} {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    i * (∫ t in (0 : ℝ)..d, r t) ≤ i * (∫ t in (0 : ℝ)..d, R t) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg i)
  refine intervalIntegral.integral_mono_on_of_le_Ioo hd.le (neg_r_int d hd.le) (R_int d hd.le) ?_
  intro t ht
  exact le_mul_of_one_le_right (neg_r_nn ht.1.le) (neg_V_ge ht.1 (lt_trans ht.2 hd'))

/-- Reflect the left half of the exceptional cell and translate the right half. -/
private lemma neg_center {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {f a b : ℝ → ℝ} (hf : ∀ z : ℝ, 0 ≤ z → IntervalIntegrable f volume 0 z)
    (hl : ∀ t : ℝ, 0 < t → t < 1 → f (1-t) = a t)
    (hr : ∀ t : ℝ, 0 < t → f (1+t) = b t) :
    (∫ t in (1-d)..(1+d), f t) = (∫ t in (0 : ℝ)..d, a t) + (∫ t in (0 : ℝ)..d, b t) ∧
    (∫ t in (1 : ℝ)..(1+d), f t) = ∫ t in (0 : ℝ)..d, b t := by
  have h₁ : (∫ t in (1-d)..1, f t) = ∫ t in (0 : ℝ)..d, a t := by
    calc
      _ = ∫ t in (0 : ℝ)..d, f (1-t) := by rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      _ = _ := intervalIntegral.integral_congr_Ioo_of_le hd.le (fun t ht => hl t ht.1 (lt_trans ht.2 hd'))
  have h₂ : (∫ t in (1 : ℝ)..(1+d), f t) = ∫ t in (0 : ℝ)..d, b t := by
    calc
      _ = ∫ t in (0 : ℝ)..d, f (1+t) := by rw [intervalIntegral.integral_comp_add_left, add_zero]
      _ = _ := intervalIntegral.integral_congr_Ioo_of_le hd.le (fun t ht => hr t ht.1)
  refine ⟨?_, h₂⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hf _ (sub_pos.mpr hd').le).symm.trans (hf 1 zero_le_one))
    ((hf 1 zero_le_one).symm.trans (hf (1+d) (by positivity))), h₁, h₂]

private lemma neg_V_left (t : ℝ) (ht : 0 < t) : V (1-t) = r t := by
  rw [V, sub_sub_cancel, abs_of_pos ht]

private lemma neg_V_right (t : ℝ) (ht : 0 < t) : V (1+t) = r t := by
  rw [V, abs_sub_comm, add_sub_cancel_left, abs_of_pos ht]

private lemma neg_R_left (t : ℝ) (ht : 0 < t) (hu : t < 1) : R (1-t) = R t := by
  rw [R, neg_V_left t ht, R, V, abs_of_pos (sub_pos.mpr hu), mul_comm]

private lemma neg_R_right (t : ℝ) (ht : 0 < t) : R (1+t) = L t := by
  rw [R, neg_V_right t ht, L, U, mul_comm]

private lemma neg_V_anti {x : ℝ} (hx : 1 < x) (t : ℝ) (ht : x ≤ t) : V t ≤ V x := by
  rw [V, V, abs_sub_comm 1 t, abs_sub_comm 1 x, abs_of_pos (sub_pos.mpr hx),
    abs_of_pos (sub_pos.mpr (lt_of_lt_of_le hx ht))]
  exact neg_r_anti (sub_pos.mpr hx) (by linarith)

private lemma neg_R_anti {x : ℝ} (hx : 1 < x) (t : ℝ) (ht : x ≤ t) : R t ≤ R x :=
  mul_le_mul (neg_r_anti (by linarith : 0 < x) ht) (neg_V_anti hx t ht)
    (neg_r_nn (abs_nonneg _)) (neg_r_nn (by linarith))

private lemma neg_U_anti {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) : U t ≤ U x :=
  neg_r_anti (by linarith : 0 < 1+x) (add_le_add_right ht _)

private lemma neg_U_err {i N : ℕ} (hi : 0 < i) {d : ℝ} (hd : 0 < d)
    (he : (i : ℝ) * (2*d) = 1) (hx : d ≤ (N : ℝ)/i) : 0 ≤ err i N U := by
  have h := neg_grid_regular N hi hd he U_int (fun a b c ha hb hab =>
    neg_r_pair (by linarith : 0 < 1+a) (by linarith : 0 < 1+b) (by linarith : 1+a+(1+b) = 2*(1+c)))
  have hx' := lt_of_lt_of_le hd hx
  have ht := neg_tail hd he U_int hx' (fun _ h => neg_U_anti hx'.le h)
  have hs := neg_first (y := U ((N : ℝ)/i)) hd he (U_int d hd.le)
    (fun _ hp hl => neg_U_anti hp.le (le_trans hl.le hx))
  linarith only [h, ht, hs]

private lemma neg_L_err {i N : ℕ} (hi : 0 < i) {d : ℝ} (hd : 0 < d)
    (he : (i : ℝ) * (2*d) = 1) (hx : 0 < (N : ℝ)/i) :
    i * (∫ t in (0 : ℝ)..d, L t) - L ((N : ℝ)/i)/2 ≤ err i N L := by
  have h := neg_grid_regular N hi hd he L_int (fun a b c ha hb hab =>
    neg_product_pair ha hb hab (by linarith : 0 < 1+a) (by linarith : 0 < 1+b)
      (by linarith : 1+a+(1+b) = 2*(1+c)))
  have ht := neg_tail hd he L_int hx (fun t hp =>
    mul_le_mul (neg_r_anti hx hp) (neg_U_anti hx.le hp)
      (neg_r_nn (by linarith : 0 ≤ 1+t)) (neg_r_nn hx.le))
  linarith only [h, ht]

private lemma neg_V_at_one : V 1 = 0 := by
  simp [V, r, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]

private lemma neg_R_at_one : R 1 = 0 := by
  rw [R, neg_V_at_one, mul_zero]

/-- Lower bounds for the four errors from the subtracted terms in the row. -/
lemma negative_errors (i N : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
    let x := (N : ℝ) / i
    let b := 2.38 * (i : ℝ) ^ (2/3 : ℝ)
    0 ≤ err i N U ∧
    (i = N → 3*b - L 1/2 ≤ err i N L + err i N R ∧ b + 1/2 ≤ err i N V) ∧
    (i < N → 4*b - (L x + L (x-1))/2 ≤ err i N L + err i N R ∧
      2*b + 1/2 - V x/2 ≤ err i N V) := by
  dsimp only
  let d : ℝ := 1/(2*i)
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := by
    unfold d
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have he : (i : ℝ) * (2*d) = 1 := by unfold d; field_simp
  have hx : 1 ≤ (N : ℝ)/i := by
    rw [le_div_iff₀ hi', one_mul]
    exact_mod_cast hiN
  refine ⟨neg_U_err hi hd he (le_trans hd'.le hx), ?_⟩
  have hL := neg_L_err hi hd he (lt_of_lt_of_le zero_lt_one hx)
  have hR := neg_grid_except hi hiN hd he R_int neg_R_at_one
    (fun a b c ha hb hab hh => by
      obtain ⟨hu,hv,hn⟩ := neg_side hab hh
      exact neg_product_pair ha hb hab hu hv hn)
  have hV := neg_grid_except hi hiN hd he V_int neg_V_at_one
    (fun a b c _ _ hab hh => by
      obtain ⟨hu,hv,hn⟩ := neg_side hab hh
      exact neg_r_pair hu hv hn)
  have hcR := neg_center hd hd' R_int neg_R_left neg_R_right
  have hcV := neg_center hd hd' V_int (a := r) (fun t ht _ => neg_V_left t ht) neg_V_right
  rw [hcR.1] at hR
  rw [hcV.1] at hV
  have hpair := neg_pair_first (i := i) hd hd'
  have hhalf := neg_half hi hd he
  have hfirst := neg_first (y := 1) hd he (V_int d hd.le)
    (fun t ht ht' => neg_V_ge ht (lt_trans ht' hd'))
  constructor
  · intro hiN'
    have hx1 : (N : ℝ)/i = 1 := by rw [← hiN', div_self hi'.ne']
    rw [hx1] at hL
    rw [hx1, hcR.2] at hR
    rw [hx1, hcV.2] at hV
    constructor
    · linarith only [hL, hR, hpair, hhalf, neg_R_first (i := i) hd hd']
    · linarith only [hV, hhalf, hfirst]
  · intro hiN'
    have hx' : 1 < (N : ℝ)/i := by
      rw [lt_div_iff₀ hi', one_mul]
      exact_mod_cast hiN'
    have htR := neg_tail hd he R_int (lt_trans zero_lt_one hx') (neg_R_anti hx')
    have htV := neg_tail hd he V_int (lt_trans zero_lt_one hx') (neg_V_anti hx')
    have hr : R ((N : ℝ)/i) = L ((N : ℝ)/i-1) := by
      simpa using neg_R_right _ (sub_pos.mpr hx')
    rw [hr] at htR
    constructor
    · linarith only [hL, hR, hpair, hhalf, htR]
    · linarith only [hV, hhalf, hfirst, htV]

end PengRow

end

-- Reduction of all the discrete rows to two integral estimates.
section

open Finset MeasureTheory

namespace PengRow

private lemma asm_F : F = fun t => P t + 2*Q t - L t - R t := by
  funext t
  unfold F P Q m L R U V
  ring

private lemma asm_G : G = fun t => Q t + g t + k t - U t - V t := by
  funext t
  unfold G Q g m U V
  ring

lemma F_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable F volume 0 x := by
  rw [asm_F]
  exact (((P_int x hx).add ((Q_int x hx).const_mul 2)).sub (L_int x hx)).sub (R_int x hx)

lemma G_int (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable G volume 0 x := by
  rw [asm_G]
  exact ((((Q_int x hx).add (g_int x hx)).add (k_int x hx)).sub (U_int x hx)).sub (V_int x hx)

lemma F_formula (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, F t) = (∫ t in (0 : ℝ)..x, P t) + 2 * (∫ t in (0 : ℝ)..x, Q t) -
      (∫ t in (0 : ℝ)..x, L t) - (∫ t in (0 : ℝ)..x, R t) := by
  have hpq := (P_int x hx).add ((Q_int x hx).const_mul 2)
  rw [asm_F, intervalIntegral.integral_sub (hpq.sub (L_int x hx)) (R_int x hx),
    intervalIntegral.integral_sub hpq (L_int x hx),
    intervalIntegral.integral_add (P_int x hx) ((Q_int x hx).const_mul 2),
    intervalIntegral.integral_const_mul]

lemma G_formula (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, G t) = (∫ t in (0 : ℝ)..x, Q t) + (∫ t in (0 : ℝ)..x, g t) +
      (∫ t in (0 : ℝ)..x, k t) - (∫ t in (0 : ℝ)..x, U t) - (∫ t in (0 : ℝ)..x, V t) := by
  have hqg := (Q_int x hx).add (g_int x hx)
  have hqgk := hqg.add (k_int x hx)
  rw [asm_G, intervalIntegral.integral_sub (hqgk.sub (U_int x hx)) (V_int x hx),
    intervalIntegral.integral_sub hqgk (U_int x hx),
    intervalIntegral.integral_add hqg (k_int x hx),
    intervalIntegral.integral_add (Q_int x hx) (g_int x hx)]

private lemma asm_F_err (i N : ℕ) :
    err i N F = err i N P + 2*err i N Q - err i N L - err i N R := by
  unfold err
  rw [F_formula _ (by positivity), asm_F]
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma asm_G_err (i N : ℕ) :
    err i N G = err i N Q + err i N g + err i N k - err i N U - err i N V := by
  unfold err
  rw [G_formula _ (by positivity), asm_G]
  simp only [sum_add_distrib, sum_sub_distrib]
  ring

private lemma asm_r_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : r y ≤ r x :=
  one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _)
    (Real.rpow_le_rpow hx.le hxy (by norm_num))

private lemma asm_r_one : r 1 = 1 := by norm_num [r]

private lemma asm_r_le {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (h : 1 / x^2 ≤ b^3) :
    r x ≤ b := by
  by_contra! hlt
  have hh := pow_lt_pow_left₀ hlt hb (by decide : (3 : ℕ) ≠ 0)
  rw [r, div_pow, one_pow, ← Real.rpow_mul_natCast hx.le,
    show (2/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_ofNat] at hh
  exact hh.not_ge h

private lemma asm_r_two : r 2 ≤ 0.63 := asm_r_le (by norm_num) (by norm_num) (by norm_num)

private lemma asm_r_half : r (1/2) ≤ 1.6 := asm_r_le (by norm_num) (by norm_num) (by norm_num)

private lemma asm_five {t : ℝ} (ht : 0 < t) : 1 / t^(5/3 : ℝ) = r t / t := by
  rw [split_five ht, r]
  field_simp

private lemma asm_k_half : 1 ≤ k (1/2) := by
  have h := asm_r_le (by norm_num : (0:ℝ) < 1+1/2)
    (by norm_num : (0:ℝ) ≤ 0.81) (by norm_num)
  rw [k, max_eq_left (by norm_num : (0:ℝ) ≤ 1-1/2),
    show (1:ℝ)-1/2 = 1/2 by norm_num, split_four (by norm_num : (0:ℝ) < 1/2),
    asm_five (by norm_num : (0:ℝ) < 1+1/2)]
  rw [show (2:ℝ)*(1/2) = 1 by norm_num, div_one]
  have h' : r (1+1/2)/(1+1/2) ≤ 0.54 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
  linarith only [h', asm_r_half]

private lemma asm_k_big {x : ℝ} (hx : 1 ≤ x) : 0.84/x ≤ k x := by
  have hp : 0 < x := by linarith
  have ht := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(5/3 : ℝ))
    (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ 1+x)
      (by norm_num : (0:ℝ) ≤ 5/3))
  rw [asm_five (by norm_num : (0:ℝ) < 2)] at ht
  rw [k, max_eq_right (sub_nonpos.mpr hx), Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  have hh : 1/(1+x)^(5/3 : ℝ) ≤ 0.32 := by
    linarith only [ht, asm_r_two]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le]

private lemma asm_k_one : 0.84 ≤ k 1 := by simpa using asm_k_big (x := 1) le_rfl

private noncomputable def asm_margin (x s : ℝ) : ℝ :=
  let a := r x
  (1.53 + 0.57*a)*s^2 - 1.5*s - 13/12*a + (2+a)*(3/(25*s)) +
    P x + Q x + a*(Q x + k x)/2 + 0.75*a^2 - L x/2 - a*V x

private lemma asm_reduce_s {s a z : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hz : 1.1 ≤ z) :
    z - 1.5 + 0.12*(2+a) ≤ z*s^2 - 1.5*s + (2+a)*(3/(25*s)) := by
  have h : 0.12*(2-s) ≤ 3/(25*s) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith only [sq_nonneg (s-1)]
  have h' : 0 ≤ z*(s+1)-1.5-0.12*(2+a) := by
    linarith only [ha', mul_le_mul hz (show 2 ≤ s+1 by linarith)
      (by norm_num) (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hs) h',
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2+a by linarith)]

private lemma asm_middle {s x : ℝ} (hs : 1 ≤ s) (hx : 1 < x) (hx' : x ≤ 2)
    (hv : V x ≤ s^2) : penalty x ≤ asm_margin x s := by
  have hx₀ := zero_lt_one.trans hx
  have ha : 0 ≤ r x := by unfold r; positivity
  have ha' := (asm_r_anti zero_lt_one hx.le).trans_eq asm_r_one
  have hp : 0.84*(r x)^2 ≤ P x := by
    have hk := k_anti (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < 1/x))
      (Set.mem_Ioi.mpr zero_lt_one) ((div_le_one hx₀).mpr hx.le)
    rw [P, mul_comm]
    exact mul_le_mul_of_nonneg_left (asm_k_one.trans hk) (sq_nonneg _)
  have hk : 0.42 ≤ k x := by
    refine le_trans ?_ (asm_k_big hx.le)
    apply (le_div_iff₀ hx₀).mpr
    linarith
  have hq : 0.42*r x ≤ Q x := mul_le_mul_of_nonneg_right hk ha
  have hL : L x ≤ 0.64*r x := by
    have hu := (asm_r_anti (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 1+x by linarith)).trans asm_r_two
    rw [L, U, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) ha
  have hz := asm_reduce_s hs ha ha' (z := 1.53-0.43*r x) (by linarith)
  have hpoly : 0 ≤ 0.27 - (13/12)*r x + 1.8*(r x)^2 := by
    linarith only [sq_nonneg (r x-65/216)]
  rw [penalty, if_pos hx']
  dsimp only [asm_margin]
  linarith only [hz, hp, hq, hL, mul_le_mul_of_nonneg_left (add_le_add hq hk) ha,
    mul_le_mul_of_nonneg_left hv ha, hpoly]

private lemma asm_tail_power {x : ℝ} (hx : 0 < x) :
    -(3/320 : ℝ) ≤ 1.2*(1/x)*r x - 0.75*(r x)^2 := by
  let y := (1/x)^(1/3 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hy₃ : y^3 = 1/x := root_three (by positivity)
  have hy₂ : y^2 = r x := by
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 1/x),
      show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num,
      Real.div_rpow (by norm_num) hx.le, Real.one_rpow, r]
  rw [← hy₃, ← hy₂]
  linarith only [mul_nonneg (sq_nonneg (2*y-1))
    (show 0 ≤ 32*y^3 + 12*y^2 + 4*y + 1 by positivity)]

private lemma asm_far {s x : ℝ} (hs : 1 ≤ s) (hx : 2 < x) :
    penalty x ≤ asm_margin x s := by
  have hx₀ : 0 < x := by linarith
  have ha : 0 ≤ r x := by unfold r; positivity
  have ha' := (asm_r_anti (by norm_num : (0:ℝ) < 2) hx.le).trans asm_r_two
  have hp : (r x)^2 ≤ P x := by
    have hk := k_anti (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < 1/x))
      (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1/2))
      (one_div_le_one_div_of_le (by norm_num) hx.le)
    exact le_mul_of_one_le_right (sq_nonneg _) (asm_k_half.trans hk)
  have hq : 1.2*(1/x)*r x ≤ Q x + r x*(Q x + k x)/2 := by
    have hk : 0.8*(1/x) ≤ k x := by
      refine le_trans ?_ (asm_k_big (show 1 ≤ x by linarith))
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by norm_num) hx₀.le
    have hq' := mul_nonneg ha (mul_nonneg (k_bound x hx₀).1 ha)
    unfold Q
    linarith only [mul_le_mul_of_nonneg_right hk ha, hq']
  have hl : L x ≤ (r x)^2 := by
    rw [L, U, sq]
    exact mul_le_mul_of_nonneg_left (asm_r_anti hx₀ (by linarith)) ha
  have hv : V x ≤ r x*1.6 := by
    rw [V, abs_sub_comm, abs_of_pos (by linarith : 0 < x-1), ← r_ratio hx₀ (by linarith : 0 ≤ x-1)]
    apply mul_le_mul_of_nonneg_left _ ha
    have h : 1/2 ≤ (x-1)/x := (le_div_iff₀ hx₀).mpr (by linarith)
    exact (asm_r_anti (by norm_num : (0:ℝ) < 1/2) h).trans asm_r_half
  have hz := asm_reduce_s hs ha (by linarith : r x ≤ 1)
    (z := 1.53+0.57*r x) (by linarith)
  rw [penalty, if_neg hx.not_ge]
  dsimp only [asm_margin]
  linarith only [hz, hp, hq, hl, mul_le_mul_of_nonneg_left hv ha,
    asm_tail_power hx₀, ha']

private lemma asm_end {i N : ℕ} {s : ℝ} (hs : 1 ≤ s) (hc : s^3 = i)
    (base : 3 ≤ (∫ t in (0 : ℝ)..1, F t) + (∫ t in (0 : ℝ)..1, G t))
    (hq : err i N Q ≤ (15/4+1/18)*s^2 - 3/(25*s) - Q 1/2)
    (hk : err i N k ≤ 5/6 - k 1/2)
    (hp : err i N P ≤ 3*s/2 - P 1)
    (hg : err i N g ≤ 3*(1-r 1)/4)
    (hu : 0 ≤ err i N U)
    (hl : 3*(2.38*s^2) - L 1/2 ≤ err i N L + err i N R)
    (hv : 2.38*s^2 + 1/2 ≤ err i N V) :
    (1+r 1) * (3/8*s^2 + i*r 1/6) ≤
      i * ((∫ t in (0 : ℝ)..1, F t) + r 1 * (∫ t in (0 : ℝ)..1, G t)) -
      err i N F - r 1 * err i N G + (i * lower 1 - penalty 1) := by
  have h₁ : L 1 = r 2 := by norm_num [L, U, asm_r_one]
  rw [h₁] at hl
  rw [Q, asm_r_one, mul_one] at hq
  rw [P, asm_r_one, one_div_one, one_pow, one_mul] at hp
  rw [asm_r_one] at hg
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hw : -1.9*s^2-1.5*s+1.8 ≤ -err i N F - err i N G := by
    rw [asm_F_err, asm_G_err]
    linarith only [hl, hv, hu, hp, hq, hg, hk, asm_r_two, asm_k_one, sq_nonneg s,
      show 0 ≤ 3/(25*s) by positivity]
  have hl₁ : 0 ≤ lower 1 := by
    dsimp only [lower]
    rw [if_pos (by norm_num : (1:ℝ) ≤ 2)]
    exact mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 3/20).trans (le_max_left _ _))
  have hp₁ : penalty 1 = 0 := if_pos (by norm_num : (1:ℝ) ≤ 2)
  have hpoly : 0 ≤ 8/3*s^3 - 2.65*s^2 - 1.5*s + 1.8 := by
    linarith only [pow_nonneg (sub_nonneg.mpr hs) 3, sq_nonneg (s-1), hs]
  rw [asm_r_one, hp₁]
  have hi' : (0:ℝ) ≤ i := Nat.cast_nonneg _
  linarith only [hw, hc, hpoly, mul_nonneg hi' hl₁, mul_le_mul_of_nonneg_left base hi']

private lemma asm_interior {i N : ℕ} {s x : ℝ} (hs : 1 ≤ s) (hx : 1 < x)
    (hxv : V x ≤ s^2)
    (cont : r x * (1+r x)/6 ≤
      (∫ t in (0 : ℝ)..x, F t) + r x * (∫ t in (0 : ℝ)..x, G t) + lower x)
    (hq : err i N Q ≤ (15/4+1/18)*s^2 - 3/(25*s) - Q x/2)
    (hk : err i N k ≤ 5/6 - k x/2)
    (hp : err i N P ≤ 3*s/2 - P x)
    (hg : err i N g ≤ 3*(1-r x)/4)
    (hu : 0 ≤ err i N U)
    (hl : 4*(2.38*s^2) - (L x + L (x-1))/2 ≤ err i N L + err i N R)
    (hv : 2*(2.38*s^2) + 1/2 - V x/2 ≤ err i N V) :
    (1+r x) * (3/8*s^2 + i*r x/6) ≤
      i * ((∫ t in (0 : ℝ)..x, F t) + r x * (∫ t in (0 : ℝ)..x, G t)) -
      err i N F - r x * err i N G + (i * lower x - penalty x) := by
  have ha : 0 ≤ r x := by
    have := zero_lt_one.trans hx
    unfold r
    positivity
  have he : L (x-1) = r x*V x := by
    rw [L, U, V, abs_sub_comm, abs_of_pos (sub_pos.mpr hx),
      show 1+(x-1) = x by ring, mul_comm]
  rw [he] at hl
  have hF : 1.53*s^2-1.5*s+2*(3/(25*s))+P x+Q x-L x/2-r x*V x/2 ≤
      -err i N F - 3/8*s^2 := by
    rw [asm_F_err]
    linarith only [hl, hp, hq, sq_nonneg s]
  have hG : 0.57*s^2-13/12+0.75*r x+3/(25*s)+(Q x+k x)/2-V x/2 ≤
      -err i N G - 3/8*s^2 := by
    rw [asm_G_err]
    linarith only [hv, hu, hq, hg, hk, sq_nonneg s]
  have hm : penalty x ≤ asm_margin x s := by
    rcases le_or_gt x 2 with ht | ht
    · exact asm_middle hs hx ht hxv
    · exact asm_far hs ht
  dsimp only [asm_margin] at hm
  linarith only [hm, hF, mul_le_mul_of_nonneg_left hG ha,
    mul_le_mul_of_nonneg_left cont (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

private lemma asm_width {i N : ℕ} (hi : 0 < i) (hiN : i < N) :
    V ((N : ℝ)/i) ≤ (i : ℝ)^(2/3 : ℝ) := by
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  have ht : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
  have h : 1/(i : ℝ) ≤ (N : ℝ)/i - 1 := by
    rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hip]
    field_simp
    linarith
  have hv : r (1/(i : ℝ)) = (i : ℝ)^(2/3 : ℝ) := by
    rw [r, Real.div_rpow zero_le_one hip.le, Real.one_rpow, one_div_one_div]
  rw [V, abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity : 0 < 1/(i : ℝ)) h), ← hv]
  exact asm_r_anti (by positivity) h

lemma all_rows
    (base : 3 ≤ (∫ t in (0 : ℝ)..1, F t) + (∫ t in (0 : ℝ)..1, G t))
    (cont : ∀ x : ℝ, 1 < x → r x * (1+r x)/6 ≤
      (∫ t in (0 : ℝ)..x, F t) + r x * (∫ t in (0 : ℝ)..x, G t) + lower x)
    (fw : ∀ i N : ℕ, 0 < i → i ≤ N →
      let x := (N : ℝ) / i
      err i N Q ≤ (15/4+1/18)*(i : ℝ)^(2/3 : ℝ) - 3/(25*(i : ℝ)^(1/3 : ℝ)) - Q x/2 ∧
      err i N k ≤ 5/6 - k x/2)
    (rv : ∀ i N : ℕ, 0 < i → i ≤ N →
      let x := (N : ℝ) / i
      err i N P ≤ 3*(i : ℝ)^(1/3 : ℝ)/2 - P x ∧
      err i N g ≤ 3*(1-r x)/4) :
    OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H1 := by
  apply rescale χ gain_nonneg gain_upper gain_clip
  intro i N hi hiN a
  let x := (N : ℝ)/i
  let s := (i : ℝ)^(1/3 : ℝ)
  have hip : 0 < (i : ℝ) := by exact_mod_cast hi
  have hs : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast hi) (by norm_num)
  have hc : s^3 = i := root_three hip.le
  have hsq : (i : ℝ)^(2/3 : ℝ) = s^2 := by
    unfold s
    rw [← Real.rpow_mul_natCast hip.le]
    norm_num
  dsimp only
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, hsq]
  suffices h : (1+r x)*(3/8*s^2 + i*r x/6) ≤
      i * ((∫ t in (0 : ℝ)..x, F t) + r x * (∫ t in (0 : ℝ)..x, G t)) -
      err i N F - r x * err i N G + (i * lower x - penalty x) by
    refine h.trans ?_
    refine le_trans ?_ (add_le_add le_rfl (cutoff_sum i N hi hiN))
    exact le_of_eq (by dsimp only [a, x, err]; ring)
  have hfw := fw i N hi hiN
  have hrv := rv i N hi hiN
  have hn := negative_errors i N hi hiN
  dsimp only at hfw hrv hn
  rw [hsq] at hn hfw
  rcases hiN.eq_or_lt with h | h
  · obtain ⟨hl, hv⟩ := hn.2.1 h
    have hx : (N : ℝ)/i = 1 := by rw [← h, div_self hip.ne']
    rw [hx] at hfw hrv
    dsimp only [x]
    rw [hx]
    exact asm_end hs hc base hfw.1 hfw.2 hrv.1 hrv.2 hn.1 hl hv
  · obtain ⟨hl, hv⟩ := hn.2.2 h
    have hx : 1 < x := (one_lt_div hip).mpr (by exact_mod_cast h)
    exact asm_interior hs hx ((asm_width hi h).trans_eq hsq) (cont x hx)
      hfw.1 hfw.2 hrv.1 hrv.2 hn.1 hl hv

end PengRow

end

-- Finite integral formulas for the constants in the continuous estimate.
section

namespace PengRow

noncomputable def loss (t : ℝ) : ℝ := (t/(1+t))^(5/3 : ℝ)/2
noncomputable def regJ (t : ℝ) : ℝ := (r t)^2*(k t-3/2)
noncomputable def regK (t : ℝ) : ℝ := loss t/t

end PengRow

end

section

open Set MeasureTheory

namespace PengRow
noncomputable section

lemma regK_int : IntervalIntegrable regK volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : ContinuousOn (fun t : ℝ => (t/(1+t))^(2/3 : ℝ)/(2*(1+t))) (Icc 0 1) := by
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, 1 + t ≠ 0 := by
      intro t ht
      linarith [ht.1]
    exact (((continuousOn_id.div (continuousOn_const.add continuousOn_id) hp).rpow_const
      (fun t _ => Or.inr (by norm_num))).div
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
        (fun t ht => mul_ne_zero (by norm_num) (hp t ht)))
  refine hc.congr ?_
  intro t ht
  rcases ht.1.eq_or_lt with he | ht'
  · subst t
    norm_num [regK, loss, Real.zero_rpow]
  · unfold regK loss
    rw [split_five (by positivity : 0 < t/(1+t))]
    field_simp

lemma anchor_fold {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0:ℝ)..1/2, f t + f (1-t)) = ∫ t in (0:ℝ)..1, f t := by
  have h₁ : IntervalIntegrable f volume 0 (1/2) := by
    apply hf.mono_set
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : IntervalIntegrable f volume (1/2) 1 := by
    apply hf.mono_set
    rw [uIcc_of_le (by norm_num : (1 : ℝ)/2 ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have h₃ : IntervalIntegrable (fun t => f (1-t)) volume 0 (1/2) := by
    simpa only [sub_self, show (1:ℝ)-1/2 = 1/2 by norm_num] using (h₂.symm.comp_sub_left 1)
  rw [intervalIntegral.integral_add h₁ h₃, intervalIntegral.integral_comp_sub_left,
    sub_zero, show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

private def af₂ (v : ℝ) := (1+v^(1/3:ℝ))/(1+v^(1/3:ℝ)+(v^(1/3:ℝ))^2)
private def af₄ (v : ℝ) := af₂ v * (1+v^(2/3:ℝ))
private def au (t : ℝ) := t/(1+t)

private lemma af₂_cont : Continuous af₂ := by
  have hc := Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)
  exact (continuous_const.add hc).div ((continuous_const.add hc).add (hc.pow 2))
    (fun v => by nlinarith [sq_nonneg (v^(1/3:ℝ)+1/2)])

private lemma af₄_cont : Continuous af₄ :=
  af₂_cont.mul (continuous_const.add (Real.continuous_rpow_const (by norm_num)))

private lemma af₂_mul {v : ℝ} (hv : 0 ≤ v) :
    af₂ v * (1-v) = 1-v^(2/3:ℝ) := by
  have hs : (v^(1/3:ℝ))^2 = v^(2/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hv]
    norm_num
  have hc := root_three hv
  have hp := Real.rpow_nonneg hv (1/3:ℝ)
  unfold af₂
  rw [← hs]
  have hr : 1-v = 1-(v^(1/3:ℝ))^3 := by rw [hc]
  rw [hr]
  field_simp
  ring

private lemma af₄_mul {v : ℝ} (hv : 0 ≤ v) :
    af₄ v * (1-v) = 1-v^(4/3:ℝ) := by
  rw [af₄, mul_right_comm, af₂_mul hv,
    show v^(4/3:ℝ) = (v^(2/3:ℝ))^2 by rw [← Real.rpow_mul_natCast hv]; norm_num]
  ring

private lemma k_anchor_eq {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    2*(k t - regK t) = (af₂ (au t) + af₂ (1-au t)) * (1/(1+t)^2) + af₄ (1-t) := by
  have h₁ : 1 - au t = 1 / (1+t) := by unfold au; field_simp; ring
  have hu : 0 < au t := by unfold au; positivity
  have hv : 0 < 1 - au t := by rw [h₁]; positivity
  have hd : 1/(1+t)^2 = au t * (1-au t)/t := by rw [h₁]; unfold au; field_simp
  have hn : 1/(1+t)^(5/3:ℝ) = (1-au t)^(2/3:ℝ)*(1-au t) := by
    rw [← split_five hv, h₁, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  have hh := af₄_mul (sub_nonneg.mpr ht')
  rw [sub_sub_cancel] at hh
  have he := af₂_mul hv.le
  rw [sub_sub_cancel] at he
  rw [k, max_eq_left (sub_nonneg.mpr ht'), hn, regK, loss, hd]
  change 2*((2 - _ - _) / (2*t) - (au t)^(5/3:ℝ)/2/t) = _
  rw [split_five hu]
  field_simp
  linear_combination
    -hh - au t * af₂_mul hu.le - (1-au t) * he

private lemma au_cont : ContinuousOn au (uIcc 0 1) := by
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
    (fun t ht => by change 1+t ≠ 0; linarith [ht.1])

private lemma k_integral_eq (ik : IntervalIntegrable k volume 0 1) :
    2*((∫ t in (0:ℝ)..1, k t) - (∫ t in (0:ℝ)..1, regK t)) =
    ∫ v in (0:ℝ)..1, af₂ v + af₄ v := by
  have h₁ : IntervalIntegrable (fun t => (af₂ (au t)+af₂ (1-au t))*(1/(1+t)^2))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    refine ((af₂_cont.comp_continuousOn au_cont).add
      (af₂_cont.comp_continuousOn (continuousOn_const.sub au_cont))).mul ?_
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero _ (by change 1+t ≠ 0; linarith [ht.1]))
  have h₂ : IntervalIntegrable (fun t => af₄ (1-t)) volume 0 1 :=
    (af₄_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f' := fun t => 1/(1+t)^2) (g := fun v => af₂ v + af₂ (1-v)) au_cont
    (by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
      intro t ht
      have h : 1+t ≠ 0 := by linarith [ht.1]
      simpa only [one_mul, mul_one, add_sub_cancel_right] using!
        (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h)
    (fun t _ => by positivity)
  simp only [Function.comp_apply, show au 0 = 0 by norm_num [au],
    show au 1 = 1/2 by norm_num [au], anchor_fold (af₂_cont.intervalIntegrable 0 1)] at hs
  rw [← intervalIntegral.integral_sub ik regK_int, ← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ t in (0:ℝ)..1, (af₂ (au t)+af₂ (1-au t))*(1/(1+t)^2) + af₄ (1-t) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      exact Filter.Eventually.of_forall (fun t ht => k_anchor_eq ht.1 ht.2)
    _ = _ := by
      rw [intervalIntegral.integral_add h₁ h₂, hs, intervalIntegral.integral_comp_sub_left,
        sub_self, sub_zero, intervalIntegral.integral_add (af₂_cont.intervalIntegrable 0 1)
        (af₄_cont.intervalIntegrable 0 1)]

private def akPrim (v : ℝ) :=
  3*(v^4/4 + v^2/2 + v - Real.log (v^2+v+1))

private lemma akPrime (v : ℝ) (hv : 0 ≤ v) :
    HasDerivAt akPrim ((af₂ (v^3)+af₄ (v^3))*(3*v^2)) v := by
  have hb : v^2+v+1 ≠ 0 := by positivity
  have h := hasDerivAt_id' v
  have hd := (((((h.fun_pow 4).div_const 4).add ((h.fun_pow 2).div_const 2)).add h).sub
    ((((h.fun_pow 2).add h).add_const 1).log hb)).const_mul 3
  have he : (v^3)^(1/3:ℝ) = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num
  have hf : (v^3)^(2/3:ℝ) = v^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num
  have hc : 1+v+v^2 ≠ 0 := by positivity
  convert hd using 1 <;> try rfl
  unfold af₄ af₂
  rw [he, hf]
  norm_num
  field_simp
  ring

private lemma akIntegral :
    (∫ v in (0:ℝ)..1, af₂ v + af₄ v) = 21/4 - 3*Real.log 3 := by
  have hs := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
    (f := fun v => v^3) (f' := fun v => 3*v^2) (g := fun v => af₂ v + af₄ v)
    (fun x _ => by simpa using (hasDerivAt_id' x).fun_pow 3)
    (continuous_const.mul (continuous_id.pow 2)).continuousOn (af₂_cont.add af₄_cont)
  norm_num only [Function.comp_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    one_pow] at hs
  have hc : Continuous (fun v : ℝ => (af₂ (v^3)+af₄ (v^3))*(3*v^2)) :=
    ((af₂_cont.add af₄_cont).comp (continuous_id.pow 3)).mul (continuous_const.mul (continuous_id.pow 2))
  rw [← hs, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := akPrim)
    (by rw [uIcc_of_le zero_le_one]; exact fun v hv => akPrime v hv.1)
    (hc.intervalIntegrable 0 1)]
  norm_num [akPrim, Real.log_one]
  ring

lemma anchorK (ik : IntervalIntegrable k volume 0 1) :
    21/8 - (3/2)*1.0987 ≤ (∫ t in (0:ℝ)..1, k t) - (∫ t in (0:ℝ)..1, regK t) := by
  have hlog : Real.log 3 ≤ 1.0987 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 3)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.0987) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [(k_integral_eq ik).trans akIntegral, hlog]

end
end PengRow

end

section

open Set MeasureTheory

namespace PengRow
noncomputable section

private lemma aj_k_diff
    (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |k t - 3/2| ≤ 2*t := by
  have hk : 15/(10+9*t) ≤ k t := by
    rw [k, max_eq_left (sub_nonneg.mpr ht')]
    exact (OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.kernel_ratio_lower t ht ht').1
  rw [abs_of_nonpos (sub_nonpos.mpr (hbound t ht).2)]
  have h : 3/2 - 2*t ≤ 15/(10+9*t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma aj_r_sq {t : ℝ} (ht : 0 < t) : r t ^ 2 = t^(-4/3 : ℝ) := by
  unfold r
  rw [one_div, inv_pow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]
  norm_num

lemma regJ_int (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2) :
    IntervalIntegrable regJ volume 0 1 := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (by norm_num : (-1:ℝ) < -1/3)
  have hm : Measurable regJ := by unfold regJ r k; fun_prop
  refine (hi.const_mul 2).mono_fun' hm.aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_mem measurableSet_Ioc).mono ?_
  intro t ht
  have hp : 0 < t := ht.1
  change ‖regJ t‖ ≤ 2*t^(-1/3:ℝ)
  rw [Real.norm_eq_abs, regJ, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (aj_k_diff hbound hp ht.2) (sq_nonneg (r t))).trans ?_
  rw [aj_r_sq hp, show (-1/3 : ℝ) = -4/3 + 1 by norm_num, Real.rpow_add_one hp.ne']
  exact le_of_eq (by ring)

private def ajE (t : ℝ) := t^(-1/3:ℝ) * (1-t)^(-2/3:ℝ)

private lemma ajE_int (iR : IntervalIntegrable R volume 0 1) :
    IntervalIntegrable ajE volume 0 1 := by
  have hm : Measurable ajE := by unfold ajE; fun_prop
  refine iR.mono_fun' hm.aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_mem measurableSet_Ioc).mono ?_
  intro t ht
  have hp : 0 < t := ht.1
  have hv : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have he : t^(-1/3:ℝ) ≤ t^(-(2/3):ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hp ht.2 (by norm_num)
  change ‖ajE t‖ ≤ R t
  rw [Real.norm_eq_abs, ajE, abs_of_nonneg (by positivity), R, V, abs_of_nonneg hv]
  unfold r
  rw [one_div, one_div, ← Real.rpow_neg hp.le, ← Real.rpow_neg hv]
  simp only [neg_div] at he ⊢
  exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hv _)

private def ajSub (v : ℝ) := v^3 / (1+v^3)
private def ajRat (v : ℝ) := 3/(1-v+v^2)

private lemma ajSub_formula {v : ℝ} (hv : 0 < v) :
    (ajE (ajSub v) + ajE (1-ajSub v)) * (3*v^2/(1+v^3)^2) = ajRat v := by
  have hu : 1-ajSub v = 1/(1+v^3) := by unfold ajSub; field_simp; ring
  have h₁ : (v^3)^(-1/3:ℝ) = 1/v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num [Real.rpow_neg_one]
  have h₂ : (v^3)^(-2/3:ℝ) = 1/v^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num [Real.rpow_neg (by positivity : 0 ≤ v)]
  have h₃ : (1+v^3)^(-1/3:ℝ) * (1+v^3)^(-2/3:ℝ) = 1/(1+v^3) := by
    rw [← Real.rpow_add (by positivity), show (-1/3:ℝ) + -2/3 = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hd : 0 < 1-v+v^2 := by nlinarith [sq_nonneg (v-1/2)]
  rw [ajE, ajE, sub_sub_cancel, hu, ajSub, ajRat]
  simp only [Real.div_rpow (by positivity : 0 ≤ v^3) (by positivity : 0 ≤ 1+v^3),
    Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 1+v^3), h₁, h₂,
    Real.one_rpow, div_mul_div_comm, h₃]
  field_simp
  ring

private lemma ajE_eq (iR : IntervalIntegrable R volume 0 1) :
    (∫ t in (0:ℝ)..1, ajE t) = ∫ v in (0:ℝ)..1, ajRat v := by
  have hc : ContinuousOn ajSub (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (continuousOn_id.pow 3).div (continuousOn_const.add (continuousOn_id.pow 3)) ?_
    intro x hx
    have hx₀ : 0 ≤ x := hx.1
    change 1+x^3 ≠ 0
    positivity
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f' := fun v => 3*v^2/(1+v^3)^2) (g := fun t => ajE t + ajE (1-t)) hc
    (by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
      intro v hv
      have hv₀ : 0 < v := hv.1
      have dh := (hasDerivAt_id' v).fun_pow 3
      have hd := dh.div (dh.const_add 1) (by positivity : 1 + v^3 ≠ 0)
      convert hd using 1 <;> try rfl
      norm_num
      ring)
    (fun v _ => by positivity)
  simp only [Function.comp_apply, show ajSub 0 = 0 by norm_num [ajSub],
    show ajSub 1 = 1/2 by norm_num [ajSub], anchor_fold (ajE_int iR)] at hs
  rw [← hs]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  exact Filter.Eventually.of_forall (fun v hv => ajSub_formula hv.1)

private def ajMaj (v : ℝ) :=
  3*(1+v*(1-v)+(v*(1-v))^2+(v*(1-v))^3)+4*(v*(1-v))^4
private def ajMp (v : ℝ) :=
  3*v + 3*v^2/2 - 3*v^4/4 - 2*v^5/5 - 7*v^6/6 + 3*v^7 - 2*v^8 + 4*v^9/9

private lemma ajMp_deriv (v : ℝ) : HasDerivAt ajMp (ajMaj v) v := by
  have h := hasDerivAt_id' v
  have hd := (((((((h.const_mul 3).add (((h.fun_pow 2).const_mul 3).div_const 2)).sub
    (((h.fun_pow 4).const_mul 3).div_const 4)).sub
    (((h.fun_pow 5).const_mul 2).div_const 5)).sub
    (((h.fun_pow 6).const_mul 7).div_const 6)).add
    ((h.fun_pow 7).const_mul 3)).sub ((h.fun_pow 8).const_mul 2)).add
    (((h.fun_pow 9).const_mul 4).div_const 9)
  convert hd using 1 <;> try rfl
  unfold ajMaj
  norm_num
  ring

private lemma ajE_bound (iR : IntervalIntegrable R volume 0 1) :
    (∫ t in (0:ℝ)..1, ajE t) ≤ 2*1.8139 := by
  have hi : IntervalIntegrable ajMaj volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold ajMaj
    fun_prop
  have hr : IntervalIntegrable ajRat volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold ajRat
    exact continuous_const.div ((continuous_const.sub continuous_id).add (continuous_id.pow 2))
      (fun v => by nlinarith [sq_nonneg (v-1/2)])
  rw [ajE_eq iR]
  refine (intervalIntegral.integral_mono_on zero_le_one hr hi ?_).trans ?_
  · intro v _
    have h : 0 < 1-v+v^2 := by nlinarith [sq_nonneg (v-1/2)]
    rw [ajRat, div_le_iff₀ h, ajMaj]
    nlinarith only [mul_nonneg (show 0 ≤ 1-4*(v*(1-v)) by nlinarith [sq_nonneg (2*v-1)])
      (show 0 ≤ (v*(1-v))^4 by positivity)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => ajMp_deriv v) hi]
    norm_num [ajMp]

private def ajN (t : ℝ) := 2-(1+t)^(-(5/3):ℝ)-(1-t)^(4/3:ℝ)-3*t
private def ajS (t : ℝ) := t^(-4/3:ℝ) * ajN t / 2
private def ajA (t : ℝ) := 3/4 * (t^(4/3:ℝ) * (1-loss t) - ajS t)
private def ajX (t : ℝ) := t^(-4/3:ℝ)*((1+t)^(-8/3:ℝ)-1) + t^2*(1+t)^(-8/3:ℝ)
private def ajY (t : ℝ) := t^(-4/3:ℝ)*((1-t)^(1/3:ℝ)-1)

private lemma ajN_eq {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ajN t = 2*t*(k t - 3/2) := by
  rw [ajN, k, max_eq_left (sub_nonneg.mpr hu),
    Real.rpow_neg (by positivity : 0 ≤ 1+t), ← one_div]
  field_simp

private lemma ajS_cont
    (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2) :
    ContinuousOn ajS (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst x
    have h0 : ajS 0 = 0 := by norm_num [ajS, Real.zero_rpow]
    have ht : ContinuousWithinAt (fun t : ℝ => 2*t^(2/3:ℝ)) (Icc 0 1) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousWithinAt
    rw [ContinuousWithinAt, h0]
    apply squeeze_zero_norm' (a := fun t : ℝ => 2*t^(2/3:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      rcases ht'.1.eq_or_lt with he | hp
      · subst t
        norm_num [h0, Real.zero_rpow]
      rw [ajS, ajN_eq hp ht'.2, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hp.le _), abs_of_pos (by positivity : 0 < 2*t),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have he : t^(2/3:ℝ) = t^(-4/3:ℝ) * t^2 := by
        rw [← Real.rpow_ofNat, ← Real.rpow_add hp]
        norm_num
      rw [he]
      have hm := mul_le_mul_of_nonneg_left (aj_k_diff hbound hp ht'.2)
        (by positivity : 0 ≤ t^(-4/3:ℝ)*t)
      linarith only [hm]
    · simpa [ContinuousWithinAt, Real.zero_rpow] using ht
  · apply ContinuousAt.continuousWithinAt
    have hd : 0 < 1+x := by positivity
    have ha : ContinuousAt (fun t : ℝ => (1+t)^(-(5/3):ℝ)) x :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hd.ne')
    have hb : ContinuousAt (fun t : ℝ => (1-t)^(4/3:ℝ)) x :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
    exact ((continuousAt_id.rpow_const (Or.inl h.ne')).mul
      (((continuousAt_const.sub ha).sub hb).sub (continuousAt_const.mul continuousAt_id))).div_const 2

private lemma aj_loss_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt loss (5/6*t^(2/3:ℝ)*(1+t)^(-8/3:ℝ)) t := by
  have hu : 0 < t/(1+t) := by positivity
  have h : HasDerivAt (fun s : ℝ => s/(1+s)) (1/(1+t)^2) t := by
    simpa only [one_mul, mul_one, add_sub_cancel_right] using!
      (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by positivity : 1+t ≠ 0)
  have hd := (h.rpow_const (p := (5/3:ℝ)) (Or.inl hu.ne')).div_const 2
  convert hd using 1 <;> try rfl
  rw [show (5/3:ℝ)-1 = 2/3 by norm_num, Real.div_rpow ht.le (by positivity),
    show (-8/3:ℝ) = -(2/3 + 2) by norm_num, Real.rpow_neg (by positivity : 0 ≤ 1+t),
    Real.rpow_add (by positivity : 0 < 1+t), Real.rpow_ofNat]
  field_simp
  ring

private lemma ajN_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt ajN (5/3*(1+t)^(-8/3:ℝ)+4/3*(1-t)^(1/3:ℝ)-3) t := by
  have h := hasDerivAt_id' t
  have hp : 0 < 1+t := by positivity
  have hn : 0 < 1-t := sub_pos.mpr hu
  have hd := ((((h.const_add 1).rpow_const (p := (-(5/3):ℝ)) (Or.inl hp.ne')).const_sub 2).sub
    ((h.const_sub 1).rpow_const (p := (4/3:ℝ)) (Or.inl hn.ne'))).sub (h.const_mul 3)
  convert hd using 1 <;> try rfl
  rw [show (4/3:ℝ) - 1 = 1/3 by norm_num, show (-(5/3):ℝ)-1 = -8/3 by norm_num]
  ring

private lemma ajS_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt ajS (-4/3*regJ t + t^(-4/3:ℝ)/2 *
      (5/3*(1+t)^(-8/3:ℝ)+4/3*(1-t)^(1/3:ℝ)-3)) t := by
  have hd := ((Real.hasDerivAt_rpow_const (p := (-4/3:ℝ)) (Or.inl ht.ne')).mul
    (ajN_deriv ht hu)).div_const 2
  convert hd using 1 <;> try rfl
  rw [Real.rpow_sub_one ht.ne', ajN_eq ht hu.le, regJ, aj_r_sq ht]
  field_simp

private lemma aj_g_loss {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    g t = t^(1/3:ℝ)*(1-loss t) := by
  rw [g, kflip_small ht hu, loss, Real.div_rpow ht.le (by positivity),
    split_five (by positivity : 0 < 1+t), r, mul_sub, mul_one, ← mul_div_assoc,
    ← mul_div_assoc, ← mul_div_assoc, ← Real.rpow_add ht, show (1/3:ℝ)+5/3 = 2 by norm_num, Real.rpow_ofNat]
  field_simp

private lemma ajA_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt ajA (g t + regJ t - 5/8*ajX t - 1/2*ajY t) t := by
  have hd := (((Real.hasDerivAt_rpow_const (p := (4/3:ℝ)) (Or.inl ht.ne')).mul
    ((aj_loss_deriv ht).const_sub 1)).sub (ajS_deriv ht hu)).const_mul (3/4)
  convert hd using 1 <;> try rfl
  have he : t^(4/3:ℝ)*t^(2/3:ℝ) = t^2 := by
    rw [← Real.rpow_add ht, show (4/3:ℝ)+2/3 = 2 by norm_num, Real.rpow_ofNat]
  rw [aj_g_loss ht hu.le, show (4/3:ℝ)-1 = 1/3 by norm_num, ajX, ajY]
  linear_combination 5/8*(1+t)^(-8/3:ℝ)*he

private def ajU (t : ℝ) := t/(1+t)
private def ajF (u : ℝ) := -3*u^(-1/3:ℝ) - 3*u^(2/3:ℝ) + 3/5*u^(5/3:ℝ)
private def ajB (t : ℝ) := 3*t^(-1/3:ℝ) + ajF (ajU t) - ajF (1-ajU t)
private def ajC (t : ℝ) := 3*(t^(-1/3:ℝ)*(1-(1-t)^(1/3:ℝ)))

private lemma ajU_one {t : ℝ} (ht : 0 ≤ t) : 1-ajU t = 1/(1+t) := by
  unfold ajU
  field_simp
  ring

private lemma ajU_cont : ContinuousOn ajU (Icc 0 1) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id)
    (fun x hx => by change 1+x ≠ 0; linarith [hx.1])

private lemma ajF_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt ajF (u^(-4/3:ℝ)*(1-u)^2) u := by
  have hd := (((Real.hasDerivAt_rpow_const (p := (-1/3:ℝ)) (Or.inl hu.ne')).const_mul (-3)).sub
    ((Real.hasDerivAt_rpow_const (p := (2/3:ℝ)) (Or.inl hu.ne')).const_mul 3)).add
    ((Real.hasDerivAt_rpow_const (p := (5/3:ℝ)) (Or.inl hu.ne')).const_mul (3/5))
  convert hd using 1 <;> try rfl
  have he : u^(5/3-1:ℝ) = u^(-4/3:ℝ) * u^2 := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add hu]
    norm_num
  rw [he, show (-1/3:ℝ)-1 = -4/3 by norm_num, show (2/3:ℝ)-1 = -4/3 + 1 by norm_num,
    Real.rpow_add_one hu.ne']
  ring

private lemma ajB_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt ajB (ajX t) t := by
  have hu : 0 < ajU t := by unfold ajU; positivity
  have hv : 0 < 1-ajU t := by rw [ajU_one ht.le]; positivity
  have h : HasDerivAt ajU (1/(1+t)^2) t := by
    simpa only [one_mul, mul_one, add_sub_cancel_right] using!
      (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by positivity : 1+t ≠ 0)
  have hd := (((Real.hasDerivAt_rpow_const (p := (-1/3:ℝ)) (Or.inl ht.ne')).const_mul 3).add
    ((ajF_deriv hu).comp t h)).sub ((ajF_deriv hv).comp t (h.const_sub 1))
  convert hd using 1 <;> try rfl
  have he : (1+t)^(-8/3:ℝ) = 1/((1+t)^(-4/3:ℝ)*(1+t)^4) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add (by positivity : 0 < 1+t),
      show (-8/3:ℝ) = -(-4/3+4) by norm_num, Real.rpow_neg (by positivity : 0 ≤ 1+t), one_div]
  rw [ajX, he, show (-1/3:ℝ)-1 = -4/3 by norm_num, sub_sub_cancel, ajU_one ht.le, ajU,
    Real.div_rpow ht.le (by positivity), Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  field_simp
  ring

private lemma ajC_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt ajC (ajY t + ajE t) t := by
  have hd := ((Real.hasDerivAt_rpow_const (p := (-1/3:ℝ)) (Or.inl ht.ne')).mul
    ((((hasDerivAt_id' t).const_sub 1).rpow_const
      (p := (1/3:ℝ)) (Or.inl (sub_pos.mpr hu).ne')).const_sub 1)).const_mul 3
  convert hd using 1 <;> try rfl
  rw [ajY, ajE, show (-1/3:ℝ)-1 = -4/3 by norm_num, show (1/3:ℝ)-1 = -2/3 by norm_num]
  ring

private lemma ajGap_cont (a : ℝ) (ha : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 1+a*t) :
    ContinuousOn (fun t : ℝ => t^(-1/3:ℝ)*(1-(1+a*t)^(1/3:ℝ))) (Icc 0 1) := by
  let z (t : ℝ) := (1+a*t)^(1/3:ℝ)
  have hz : Continuous z :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp
      (continuous_const.add (continuous_const.mul continuous_id))
  have hd (t : ℝ) : 0 < 1+z t+z t^2 := by nlinarith [sq_nonneg (z t+1/2)]
  have hc : Continuous (fun t : ℝ => -a*t^(2/3:ℝ)/(1+z t+z t^2)) :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).div
      ((continuous_const.add hz).add (hz.pow 2)) (fun t => (hd t).ne')
  refine hc.continuousOn.congr ?_
  intro t ht
  change t^(-1/3:ℝ)*(1-z t) = _
  have he : t^(-1/3:ℝ)*t = t^(2/3:ℝ) := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      norm_num [Real.zero_rpow]
    rw [← Real.rpow_add_one h.ne']
    norm_num
  have hf : (1-z t)*(1+z t+z t^2) = -a*t := by
    have h : z t ^ 3 = 1+a*t := root_three (ha t ht)
    linear_combination -h
  rw [eq_div_iff (hd t).ne', mul_assoc, hf, ← he]
  ring

private lemma ajA_cont (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2) :
    ContinuousOn ajA (Icc 0 1) := by
  have hc : ContinuousOn loss (Icc 0 1) :=
    (ajU_cont.rpow_const (fun _ _ => Or.inr (by norm_num))).div_const 2
  exact continuousOn_const.mul
    (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).continuousOn.mul
      (continuousOn_const.sub hc)).sub (ajS_cont hbound))

private lemma ajB_cont : ContinuousOn ajB (Icc 0 1) := by
  have hc : ContinuousOn (fun t => 1-ajU t) (Icc 0 1) :=
    continuousOn_const.sub ajU_cont
  have hp : ∀ t ∈ Icc (0:ℝ) 1, 1-ajU t ≠ 0 := by
    intro t ht
    rw [ajU_one ht.1]
    have h : 0 ≤ t := ht.1
    positivity
  have hf : ContinuousOn (fun t => ajF (1-ajU t)) (Icc 0 1) :=
    ((continuousOn_const.mul (hc.rpow_const (fun t ht => Or.inl (hp t ht)))).sub
      (continuousOn_const.mul (hc.rpow_const (fun _ _ => Or.inr (by norm_num))))).add
        (continuousOn_const.mul (hc.rpow_const (fun _ _ => Or.inr (by norm_num))))
  have hg := ajGap_cont 1 (by intro t ht; linarith [ht.1])
  have hh : ContinuousOn (fun t : ℝ =>
      3*(t^(-1/3:ℝ)*(1-(1+1*t)^(1/3:ℝ))) - 3*(ajU t)^(2/3:ℝ)
      + 3/5*(ajU t)^(5/3:ℝ) - ajF (1-ajU t)) (Icc 0 1) :=
    (((continuousOn_const.mul hg).sub
      (continuousOn_const.mul (ajU_cont.rpow_const (fun _ _ => Or.inr (by norm_num))))).add
      (continuousOn_const.mul (ajU_cont.rpow_const (fun _ _ => Or.inr (by norm_num))))).sub hf
  refine hh.congr ?_
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  have hq : (ajU t)^(-1/3:ℝ) = t^(-1/3:ℝ)*(1+t)^(1/3:ℝ) := by
    rw [ajU, Real.div_rpow ht₀ (by positivity), neg_div, Real.rpow_neg (by positivity : 0 ≤ 1+t),
      div_inv_eq_mul]
  rw [ajB, ajF, hq]
  simp only [one_mul]
  ring

private lemma ajC_cont : ContinuousOn ajC (Icc 0 1) := by
  have h := ajGap_cont (-1) (by intro t ht; linarith [ht.2])
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact continuousOn_const.mul h

private def ajPrim (t : ℝ) := ajA t + 5/8*ajB t + 1/2*ajC t

private lemma ajPrim_delta : ajPrim 1 - ajPrim 0 = 9/8 := by
  have hk : k 1 = 1 - loss 1 := by
    rw [k, loss, Real.div_rpow (by norm_num) (by norm_num)]
    norm_num [Real.zero_rpow]
    ring
  have h₁ : ajA 1 = 9/8 := by
    rw [ajA, ajS, ajN_eq zero_lt_one le_rfl, hk, Real.one_rpow, Real.one_rpow]
    ring
  have h₂ : ajB 1 = 3 := by
    rw [ajB, show 1-ajU 1 = ajU 1 by norm_num [ajU], Real.one_rpow]
    ring
  rw [ajPrim, ajPrim, h₁, h₂]
  norm_num [ajA, ajS, ajB, ajC, ajF, ajU, Real.zero_rpow]

lemma anchorJ (hbound : ∀ t : ℝ, 0 < t → 0 ≤ k t ∧ k t ≤ 3/2)
    (iR : IntervalIntegrable R volume 0 1) (ig : IntervalIntegrable g volume 0 1) :
    -27/8 - 1.8139 ≤ (∫ t in (0:ℝ)..1, g t) - 9/2 + (∫ t in (0:ℝ)..1, regJ t) := by
  have hc : ContinuousOn ajPrim (Icc 0 1) :=
    ((ajA_cont hbound).add (continuousOn_const.mul ajB_cont)).add
      (continuousOn_const.mul ajC_cont)
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt ajPrim (g t + regJ t + 1/2*ajE t) t := by
    intro t ht
    have h := ((ajA_deriv ht.1 ht.2).add ((ajB_deriv ht.1).const_mul (5/8))).add
      ((ajC_deriv ht.1 ht.2).const_mul (1/2))
    convert h using 1 <;> try rfl
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    ((ig.add (regJ_int hbound)).add ((ajE_int iR).const_mul (1/2)))
  rw [intervalIntegral.integral_add (ig.add (regJ_int hbound)) ((ajE_int iR).const_mul (1/2)),
    intervalIntegral.integral_add ig (regJ_int hbound), intervalIntegral.integral_const_mul,
    ajPrim_delta] at h
  linarith only [h, ajE_bound iR]

end
end PengRow

end

-- Reflection and the substitution u = t/(1+t).
section

open Set MeasureTheory
namespace PengRow
noncomputable section

private lemma reflectR {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : R (1-t) = R t := by
  rw [R, R, V, V, sub_sub_cancel, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu), mul_comm]

lemma l_half :
    2*(∫ t in (0:ℝ)..1, L t) = (∫ t in (0:ℝ)..1, R t) := by
  let f := fun t : ℝ => t/(1+t)
  have hc : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by change 1+t ≠ 0; linarith [ht.1])
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f' := fun t => 1/(1+t)^2) (g := fun v => R v + R (1-v)) hc
    (by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
      intro t ht
      have h : 1+t ≠ 0 := by linarith [ht.1]
      simpa only [one_mul, mul_one, add_sub_cancel_right] using!
        (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h)
    (fun t _ => by positivity)
  simp only [Function.comp_apply, show f 0 = 0 by norm_num [f],
    show f 1 = 1/2 by norm_num [f], anchor_fold (R_int 1 zero_le_one)] at hs
  rw [← hs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  refine Filter.Eventually.of_forall ?_
  intro t ht
  have h := ht.1
  have h₁ : 1-f t = 1/(1+t) := by unfold f; field_simp; ring
  have h₂ : 0 < 1-f t := by rw [h₁]; positivity
  have h₃ : 0 < f t := by unfold f; positivity
  rw [reflectR h₃.le (by linarith), R, V, abs_of_pos h₂, h₁, L, U]
  unfold r f
  rw [Real.div_rpow h.le (by positivity), Real.div_rpow zero_le_one (by positivity),
    Real.one_rpow]
  have he : ((1+t)^(2/3:ℝ))^3 = (1+t)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [← he, ← two_mul]
  field_simp

lemma r_weight :
    2*(∫ t in (0:ℝ)..1, R t * (1-t)) = (∫ t in (0:ℝ)..1, R t) := by
  have ir := R_int 1 zero_le_one
  have i₁ := ir.mul_continuousOn (g := fun t => 1-t) (continuous_const.sub continuous_id).continuousOn
  have i₂ := ir.mul_continuousOn (g := fun t => t) continuous_id.continuousOn
  have h : (∫ t in (0:ℝ)..1, R t * (1-t)) = ∫ t in (0:ℝ)..1, R t * t := by
    have he := intervalIntegral.integral_comp_sub_left (fun t => R t * t) (1 : ℝ)
      (a := (0:ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [reflectR ht.1 ht.2]
  rw [two_mul]
  calc
    _ = (∫ t in (0:ℝ)..1, R t * (1-t)) + ∫ t in (0:ℝ)..1, R t * t := by rw [h]
    _ = _ := by
      rw [← intervalIntegral.integral_add i₁ i₂]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      ring

end
end PengRow

end

-- A common primitive for the two endpoint cancellations.
section

open Set MeasureTheory
namespace PengRow
noncomputable section

def symGap (t : ℝ) := 2 - (1+t)^(1/3:ℝ) - (1-t)^(1/3:ℝ)
def poleGap (d t : ℝ) := t^(-d) * symGap t
private def rootSec (x : ℝ) := 1/(1 + x^(1/3:ℝ) + (x^(1/3:ℝ))^2)

private lemma rootSec_id {x : ℝ} (hx : 0 ≤ x) :
    (1-x)*rootSec x = 1-x^(1/3:ℝ) := by
  have hp := Real.rpow_nonneg hx (1/3:ℝ)
  have h := root_three hx
  unfold rootSec
  field_simp
  linear_combination h

lemma poleGap_cont {d : ℝ} (hd : d < 1) : ContinuousOn (poleGap d) (Icc 0 1) := by
  have hc : Continuous rootSec := by
    have h := Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)
    exact continuous_const.div ((continuous_const.add h).add (h.pow 2))
      (fun x => by nlinarith [sq_nonneg (x^(1/3:ℝ)+1/2)])
  have hs : Continuous (fun t : ℝ => t^(1-d) * (rootSec (1-t) - rootSec (1+t))) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hd.le)).mul
      ((hc.comp (continuous_const.sub continuous_id)).sub
        (hc.comp (continuous_const.add continuous_id)))
  refine hs.continuousOn.congr ?_
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    norm_num [poleGap, symGap, Real.zero_rpow (sub_pos.mpr hd).ne']
  · have hu := rootSec_id (sub_nonneg.mpr ht.2)
    have hv := rootSec_id (by positivity : 0 ≤ 1+t)
    dsimp only [poleGap, symGap]
    rw [show 1-d = -d+1 by ring, Real.rpow_add_one h.ne']
    linear_combination -t^(-d)*hu - t^(-d)*hv

lemma pow13_eq {t : ℝ} (ht : 0 < t) :
    t^(1/3:ℝ) = t * r t := by
  rw [r, show (1/3:ℝ) = 1-2/3 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  ring

lemma neg23_eq {t : ℝ} (ht : 0 ≤ t) :
    t^(-(2/3):ℝ) = r t := by rw [r, Real.rpow_neg ht, one_div]

lemma symGap_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt symGap ((V t - U t)/3) t := by
  have hp : 0 < 1+t := by positivity
  have hm : 0 < 1-t := sub_pos.mpr hu
  have h := hasDerivAt_id' t
  have h₁ := (h.const_add 1).rpow_const (p := (1/3:ℝ)) (Or.inl hp.ne')
  have h₂ := ((hasDerivAt_const t (1:ℝ)).sub h).rpow_const (p := (1/3:ℝ)) (Or.inl hm.ne')
  apply (((hasDerivAt_const t (2:ℝ)).sub h₁).sub h₂).congr_deriv
  change _ - (0-1)*(1/3)*(1-t)^((1/3:ℝ)-1) = _
  rw [show (1/3:ℝ)-1 = -(2/3) by norm_num, neg23_eq hm.le, neg23_eq hp.le, V, U,
    abs_of_pos hm]
  ring

lemma poleGap_deriv {d t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (poleGap d)
      ((-d * (t^(-d)/t)) * symGap t + t^(-d) * ((V t - U t)/3)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := -d) (Or.inl ht.ne')).mul (symGap_deriv ht hu)
  rw [Real.rpow_sub_one ht.ne'] at h
  exact h

end
end PengRow

end

section

open Set MeasureTheory
namespace PengRow
noncomputable section

def betaPrim (t : ℝ) :=
  3/4 * ((t-1) * poleGap (2/3) t) + 3/2 * (t^(2/3:ℝ) - t^(1/3:ℝ))

lemma symGap_eq {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    symGap t = 2 - (1+t)*U t - (1-t)*V t := by
  rw [symGap, pow13_eq (by positivity : 0 < 1+t), pow13_eq (sub_pos.mpr hu), U, V,
    abs_of_pos (sub_pos.mpr hu)]

lemma neg13_eq {t : ℝ} (ht : 0 < t) :
    t^(-(1/3):ℝ) = t^(1/3:ℝ) * r t := by
  rw [← neg23_eq ht.le, ← Real.rpow_add ht]
  norm_num

private lemma betaPrime {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt betaPrim (P t + Q t - L t - R t * (1-t)) t := by
  have hp : 0 < 1+t := by positivity
  have hm : 0 < 1-t := sub_pos.mpr hu
  have hs := (((hasDerivAt_id' t).sub_const 1).mul
    (poleGap_deriv (d := 2/3) ht hu)).const_mul (3/4)
  have hc := ((Real.hasDerivAt_rpow_const (p := 2/3) (Or.inl ht.ne')).sub
    (Real.hasDerivAt_rpow_const (p := 1/3) (Or.inl ht.ne'))).const_mul (3/2)
  apply (hs.add hc).congr_deriv
  have he : P t = r t * (k (1/t) * r t) := by unfold P; ring
  rw [poleGap, symGap_eq ht hu, he, kflip_small ht hu.le, Q, L, R,
    k, max_eq_left hm.le, split_five hp, split_four hm, show (2/3:ℝ)-1 = -(1/3) by norm_num,
    show (1/3:ℝ)-1 = -(2/3) by norm_num, neg13_eq ht, neg23_eq ht.le,
    U, V, abs_of_pos hm]
  rw [show 1 / ((1+t)^(2/3:ℝ)*(1+t)) = r (1+t)/(1+t) by rw [r, div_div]]
  field_simp
  ring

lemma pq_eq :
    (∫ t in (0:ℝ)..1, P t) + (∫ t in (0:ℝ)..1, Q t) = (∫ t in (0:ℝ)..1, R t) := by
  have hc : ContinuousOn betaPrim (Icc 0 1) := by
    exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
      (poleGap_cont (by norm_num)))).add (continuousOn_const.mul
       (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).sub
          (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3))).continuousOn))
  have i₁ := P_int 1 zero_le_one
  have i₂ := Q_int 1 zero_le_one
  have i₃ := L_int 1 zero_le_one
  have i₄ := (R_int 1 zero_le_one).mul_continuousOn
    (g := fun t => 1-t) (continuous_const.sub continuous_id).continuousOn
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun _ ht => betaPrime ht.1 ht.2) (((i₁.add i₂).sub i₃).sub i₄)
  rw [intervalIntegral.integral_sub ((i₁.add i₂).sub i₃) i₄,
    intervalIntegral.integral_sub (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
    show betaPrim 1 = 0 by norm_num [betaPrim],
    show betaPrim 0 = 0 by norm_num [betaPrim, poleGap, symGap, Real.zero_rpow]] at hs
  linarith only [hs, l_half, r_weight]

end
end PengRow

end

section

namespace PengRow

open Finset MeasureTheory

noncomputable section

private def betaC : ℕ → ℝ
  | 0 => 1
  | 1 => 2/3
  | 2 => 5/9
  | 3 => 40/81
  | 4 => 110/243
  | 5 => 308/729
  | 6 => 2618/6561
  | 7 => 7480/19683
  | _ => 0

private def betaTerm (j : ℕ) (t : ℝ) := betaC j * t^((j:ℝ)-2/3)

private lemma betaTerm_int (j : ℕ) : IntervalIntegrable (betaTerm j) volume 0 (1/2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)] : -1 < (j:ℝ)-2/3)).const_mul _

private lemma betaTerm_area (j : ℕ) :
    (∫ t in (0:ℝ)..1/2, betaTerm j t) =
      (betaC j * (1/2)^j / ((j:ℝ)+1/3)) * (1/2:ℝ)^(1/3:ℝ) := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  unfold betaTerm
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < (j:ℝ)-2/3)),
    show (j:ℝ)-2/3+1 = j+1/3 by ring,
    Real.zero_rpow (by positivity : (j:ℝ)+1/3 ≠ 0),
    Real.rpow_add (by norm_num : (0:ℝ) < 1/2), Real.rpow_natCast]
  ring

private lemma betaTerm_lower {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    ∑ j ∈ range 8, betaTerm j t ≤ R t := by
  have hp := poly7 (-t) (by linarith)
  rw [← sub_eq_add_neg] at hp
  have hh : 0 ≤ r t := by unfold r; positivity
  rw [R, V, abs_of_pos (sub_pos.mpr ht₁)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hh)
  simp only [betaTerm, Real.rpow_sub ht, Real.rpow_natCast]
  norm_num [Finset.sum_range_succ, betaC, r]
  exact le_of_eq (by ring)

private lemma beta_symm :
    (∫ t in (0:ℝ)..1, R t) = 2 * ∫ t in (0:ℝ)..1/2, R t := by
  rw [← anchor_fold (R_int 1 zero_le_one), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro t ht
  have ht₁ : t < 1 := by linarith [ht.2]
  simp only [R, V, sub_sub_cancel, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht₁)]
  ring

lemma beta_lower : (5.2994 : ℝ) ≤ ∫ t in (0:ℝ)..1, R t := by
  have hi : ∀ j ∈ range 8, IntervalIntegrable (betaTerm j) volume 0 (1/2) :=
    fun j _ => betaTerm_int j
  have hsum : IntervalIntegrable (fun t => ∑ j ∈ range 8, betaTerm j t) volume 0 (1/2) := by
    rw [show (fun t => ∑ j ∈ range 8, betaTerm j t) = ∑ j ∈ range 8, betaTerm j by
      funext t
      rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum (range 8) hi
  have h := intervalIntegral.integral_mono_on_of_le_Ioo
    (by norm_num : (0:ℝ) ≤ 1/2) hsum (R_int (1/2) (by norm_num))
    (fun _ ht => betaTerm_lower ht.1 (by linarith [ht.2]))
  rw [intervalIntegral.integral_finsetSum hi] at h
  simp_rw [betaTerm_area] at h
  rw [← Finset.sum_mul] at h
  have hz : 0.7937 ≤ (1/2:ℝ)^(1/3:ℝ) := by
    by_contra! hlt
    have hpow := pow_le_pow_left₀ (by positivity) hlt.le 3
    rw [root_three (by norm_num : (0:ℝ) ≤ 1/2)] at hpow
    norm_num at hpow
  rw [beta_symm]
  norm_num [Finset.sum_range_succ, betaC] at h
  linarith only [h, hz]

lemma uv_one : (∫ t in (0:ℝ)..1, U t) + (∫ t in (0:ℝ)..1, V t) =
    3*(2:ℝ)^(1/3:ℝ) := by
  have hv : (∫ t in (0:ℝ)..1, V t) = (∫ t in (0:ℝ)..1, r (1-t)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    rw [V, abs_of_pos (sub_pos.mpr ht.2)]
  have hr : (∫ t in (0:ℝ)..2, r t) = ∫ t in (0:ℝ)..2, t^(-(2/3:ℝ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    simp only [r, Real.rpow_neg ht.1.le, one_div]
  unfold U
  rw [hv, intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left,
    add_zero, sub_self, sub_zero, show (1:ℝ)+1 = 2 by norm_num, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (r_int 1 zero_le_one)
      ((r_int 1 zero_le_one).symm.trans (r_int 2 (by norm_num))),
    hr, integral_rpow (Or.inl (by norm_num : -1 < -(2/3:ℝ))),
    show -(2/3:ℝ)+1 = 1/3 by norm_num,
    Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
  ring

private lemma ep_g {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    g t = t^(1/3:ℝ) - t^2 * (1/(1+t)^(5/3:ℝ)) / 2 := by
  rw [g, kflip_small ht hu, split_five (by positivity : 0 < 1+t), r]
  field_simp

private lemma ep_regK {t : ℝ} (ht : 0 < t) :
    regK t = t^(2/3:ℝ) * (1/(1+t)^(5/3:ℝ)) / 2 := by
  rw [regK, loss, Real.div_rpow ht.le (by positivity), split_five ht]
  field_simp

/-- The correction in the logarithmic integral covers the loss in g pointwise. -/
private lemma ep_g_sum :
    (3/4 : ℝ) ≤ (∫ t in (0:ℝ)..1, g t) + (∫ t in (0:ℝ)..1, regK t) := by
  have hpow := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (by norm_num : -1 < (1/3:ℝ))
  have hg := g_int 1 zero_le_one
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hpow (hg.add regK_int)
    (fun t ht => by
      have hp := ht.1
      have he : t^2 ≤ t^(2/3:ℝ) := by
        rw [← Real.rpow_ofNat t 2]
        exact Real.rpow_le_rpow_of_exponent_ge hp ht.2.le (by norm_num)
      rw [ep_g hp ht.2.le, ep_regK hp]
      linarith only [mul_le_mul_of_nonneg_right he
        (by positivity : 0 ≤ 1/(1+t)^(5/3:ℝ))])
  rw [intervalIntegral.integral_add hg regK_int, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num : (1/3:ℝ)+1 ≠ 0), Real.one_rpow] at h
  linarith only [h]

private lemma ep_factor {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    0.3 ≤ 1/(1+t)^(5/3:ℝ) := by
  have h₂ : (2:ℝ)^(5/3:ℝ) ≤ 10/3 := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
      (show (0:ℝ) < 3 by norm_num)).mp
    rw [← Real.rpow_mul (by norm_num), show (5/3:ℝ)*3 = 5 by norm_num,
      Real.rpow_ofNat, Real.rpow_ofNat]
    norm_num
  have h := (Real.rpow_le_rpow (by positivity : 0 ≤ 1+t) (by linarith : 1+t ≤ 2)
    (by norm_num : (0:ℝ) ≤ 5/3)).trans h₂
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]

private lemma ep_P_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    P t ≤ t^(-1/3:ℝ) - 0.15*t^(4/3:ℝ) := by
  have hs : r t * t^(1/3:ℝ) = t^(-1/3:ℝ) := by
    rw [r, one_div, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      show -(2/3:ℝ)+1/3 = -1/3 by norm_num]
  have hh : r t * t^2 = t^(4/3:ℝ) := by rw [split_four ht, mul_comm]
  rw [show P t = r t * g t by unfold P g; ring, ep_g ht hu, mul_sub, hs,
    ← mul_div_assoc, ← mul_assoc, hh]
  linarith only [mul_le_mul_of_nonneg_left (ep_factor ht hu)
    (by positivity : 0 ≤ t^(4/3:ℝ))]

private lemma ep_P_sum : (∫ t in (0:ℝ)..1, P t) ≤ 3/2 - 0.15*(3/7) := by
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (by norm_num : -1 < (-1/3:ℝ))
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (by norm_num : -1 < (4/3:ℝ))).const_mul 0.15
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (P_int 1 zero_le_one)
    (h₁.sub h₂) (fun _ ht => ep_P_bound ht.1 ht.2.le)).trans ?_
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    Real.one_rpow, Real.one_rpow, Real.zero_rpow (by norm_num : (-1/3:ℝ)+1 ≠ 0),
    Real.zero_rpow (by norm_num : (4/3:ℝ)+1 ≠ 0)]
  norm_num

lemma endpoint :
    3 ≤ (∫ t in (0 : ℝ)..1, F t) + (∫ t in (0 : ℝ)..1, G t) := by
  have h₂ : (2:ℝ)^(1/3:ℝ) ≤ 1.26 := by
    by_contra! hlt
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.26) hlt.le 3
    rw [root_three (by norm_num : (0:ℝ) ≤ 2)] at hpow
    norm_num at hpow
  rw [F_formula 1 zero_le_one, G_formula 1 zero_le_one]
  linarith only [pq_eq, l_half, h₂, uv_one, beta_lower, ep_P_sum, ep_g_sum, anchorK (k_int 1 zero_le_one)]

end
end PengRow

end

section

open Set MeasureTheory
namespace PengRow
noncomputable section

def Tgap (t : ℝ) := (r t)^2 * (U t + V t - 2)

lemma r_int01 : IntervalIntegrable r volume 0 1 := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : -1 < -(2/3 : ℝ))).congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  exact fun _ ht => neg23_eq ht.1.le

private lemma gap_control {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    |U t + V t - 2| ≤ t * (U t + V t + 1) := by
  have hp : 0 < 1+t := by positivity
  have ha := Real.rpow_pos_of_pos hp (2/3:ℝ)
  have ha₁ : U t ≤ 1 := by
    rw [U, r, div_le_iff₀ ha, one_mul]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have ha₂ : 1 ≤ (1+t)*U t := by
    rw [U, r, ← mul_div_assoc, le_div_iff₀ ha, one_mul, mul_one]
    simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+t) (by norm_num : (2/3:ℝ) ≤ 1))
  have ha₃ : 0 ≤ U t := by unfold U r; positivity
  have hb₃ : 0 ≤ V t := by unfold V r; positivity
  rcases hu.eq_or_lt with h | h
  · subst t
    have hb : V 1 = 0 := by norm_num [V, r, Real.zero_rpow]
    rw [hb]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := sub_pos.mpr h
  have hb := Real.rpow_pos_of_pos hm (2/3:ℝ)
  have hb₁ : 1 ≤ V t := by
    rw [V, abs_of_pos hm, r, le_div_iff₀ hb, one_mul]
    exact Real.rpow_le_one hm.le (by linarith) (by norm_num)
  have hb₂ : (1-t)*V t ≤ 1 := by
    rw [V, abs_of_pos hm, r, ← mul_div_assoc, div_le_iff₀ hb, one_mul, mul_one]
    simpa using Real.rpow_le_rpow_of_exponent_ge hm (by linarith) (by norm_num : (2/3:ℝ) ≤ 1)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma Tgap_int : IntervalIntegrable Tgap volume 0 1 := by
  have hm : Measurable Tgap := by unfold Tgap U V r; fun_prop
  refine (((L_int 1 zero_le_one).add (R_int 1 zero_le_one)).add r_int01).mono_fun'
    hm.aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_mem measurableSet_Ioc).mono ?_
  intro t ht
  have hp := ht.1
  have hr : 0 ≤ r t := by unfold r; positivity
  have hs : 0 ≤ U t + V t + 1 := by unfold U V r; positivity
  have hu : t*r t ≤ 1 := by rw [← pow13_eq hp]; exact Real.rpow_le_one hp.le ht.2 (by norm_num)
  change ‖Tgap t‖ ≤ L t + R t + r t
  rw [Real.norm_eq_abs, Tgap, abs_mul, abs_of_nonneg (sq_nonneg _), L, R]
  refine (mul_le_mul_of_nonneg_left (gap_control hp ht.2) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hr hs)]

private lemma Tgap_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun t => 3*poleGap (1/3) t) (Tgap t) t := by
  have he : t^(-(1/3:ℝ)) = t*(r t)^2 := by rw [neg13_eq ht, pow13_eq ht]; ring
  apply ((poleGap_deriv (d := 1/3) ht hu).const_mul 3).congr_deriv
  rw [Tgap, symGap_eq ht hu, he]
  field_simp
  ring

lemma Tgap_one :
    (∫ t in (0:ℝ)..1, Tgap t) = 6 - 3*(2:ℝ)^(1/3:ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_const.mul (poleGap_cont (by norm_num : (1/3:ℝ) < 1)) :
      ContinuousOn (fun t => 3*poleGap (1/3) t) (Icc (0:ℝ) 1))
    (fun _ ht => Tgap_deriv ht.1 ht.2) Tgap_int]
  norm_num [poleGap, symGap, Real.zero_rpow]
  ring

end
end PengRow

end

-- Remainders after inversion on the interval from 1 to x.
section

namespace PengRow

noncomputable def excess (t : ℝ) : ℝ := -m t + t^(1/3 : ℝ) - 1/2
noncomputable def tailA (t : ℝ) : ℝ := r t * excess t + t^(-(1/3 : ℝ))*loss t
noncomputable def tailB (t : ℝ) : ℝ := (r t)^2 * excess t + t^(-(1/3 : ℝ))*loss t

end PengRow

end

section

namespace PengRow

open MeasureTheory

noncomputable section

lemma flip_loss {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    k (1/t) = t*(1-loss t) := by
  have hm : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using hu)
  have ha : 1+1/t = (1+t)/t := by field_simp; ring
  rw [k, max_eq_right (sub_nonpos.mpr hm), Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0),
    sub_zero, ha, Real.div_rpow (by positivity) ht.le, one_div_div, loss,
    Real.div_rpow ht.le (by positivity)]
  field_simp

private lemma invrt_pair {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    F (1/t) * (1/t^2) = -tailA t - r t/2 + 2*t^(-(1/3):ℝ) ∧
    G (1/t) * (1/t^2) = -tailB t + t^(-(1/3):ℝ) - (r t)^2/2 + 1/t := by
  have hn : 1 < 1/t := (lt_div_iff₀ ht).mpr (by simpa using hu)
  have hm := m_recip hn
  rw [one_div_one_div] at hm
  let z := t^(1/3:ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos ht _
  have hz₁ : t^(1/3:ℝ) = z := rfl
  have hz₂ : z^2 = t^(2/3:ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hz₃ : z^3 = t := root_three ht.le
  have hr : r t = 1/z^2 := by rw [r, hz₂]
  have hi : r (1/t) = z^2 := by
    rw [r, Real.div_rpow zero_le_one ht.le, Real.one_rpow, one_div_one_div, hz₂]
  have hnz : t^(-(1/3):ℝ) = 1/z := by rw [Real.rpow_neg ht.le, hz₁, one_div]
  rw [F, G, ← hm, flip_loss ht hu.le, tailA, tailB, excess, hr, hi, hnz, hz₁, ← hz₃]
  constructor <;> field_simp <;> ring

private lemma invrt_sub (H : ℝ → ℝ) {x : ℝ} (hx : 1 < x) :
    (∫ t in (1:ℝ)..x, H t) = ∫ t in (1/x:ℝ)..1, H (1/t) * (1/t^2) := by
  have hx₀ := zero_lt_one.trans hx
  have hp : 0 < 1/x := by positivity
  have hq := (div_lt_one hx₀).mpr hx
  have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.uIcc (1/x) 1) := by
    rw [Set.uIcc_of_le hq.le]
    exact continuousOn_const.div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hp ht.1).ne')
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f' := fun t => -(1/t^2)) (g := H) hc
    (by
      rw [min_eq_left hq.le, max_eq_right hq.le]
      intro t ht
      have ht₀ := hp.trans ht.1
      simpa only [zero_mul, one_mul, zero_sub, neg_div] using!
        (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht₀.ne')
    (fun _ _ => neg_nonpos.mpr (by positivity))
  simp only [Function.comp_apply, one_div_one_div, one_div_one, mul_neg,
    intervalIntegral.integral_neg] at hs
  rw [intervalIntegral.integral_symm (1:ℝ) x] at hs
  exact (neg_inj.mp hs).symm

private lemma invrt_r4 {t : ℝ} (ht : 0 < t) : (r t)^2 = t^(-(4/3):ℝ) := by
  rw [← neg23_eq ht.le, ← Real.rpow_mul_natCast ht.le]
  norm_num

private lemma invrt_r2 {x : ℝ} (hx : 0 < x) : (1/x)^(2/3:ℝ) = r x := by
  rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow, r]

lemma invertF (x : ℝ) (hx : 1 < x) (ha : IntervalIntegrable tailA volume (1/x) 1) :
    (∫ t in (1:ℝ)..x, F t) = - (∫ t in (1/x:ℝ)..1, tailA t) -
      3/2*(1-(1/x)^(1/3:ℝ)) + 3*(1-r x) := by
  have hx₀ := zero_lt_one.trans hx
  have hp : 0 < 1/x := by positivity
  have hq := (div_lt_one hx₀).mpr hx
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 1/x) (b := 1)
    (by norm_num : -1 < -(1/3:ℝ))
  have h₂ := intervalIntegral.intervalIntegrable_rpow' (a := 1/x) (b := 1)
    (by norm_num : -1 < -(2/3:ℝ))
  have ha' : IntervalIntegrable (fun t => -tailA t) volume (1/x) 1 := ha.neg
  rw [invrt_sub F hx]
  calc
    _ = ∫ t in (1/x:ℝ)..1, -tailA t - (1/2)*t^(-(2/3):ℝ) + 2*t^(-(1/3):ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hq.le
      intro t ht
      have h := hp.trans ht.1
      dsimp only
      rw [(invrt_pair h ht.2).1, neg23_eq h.le]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (ha'.sub (h₂.const_mul (1/2))) (h₁.const_mul 2),
        intervalIntegral.integral_sub ha' (h₂.const_mul (1/2)),
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inl (by norm_num)),
        show -(2/3:ℝ)+1 = 1/3 by norm_num, show -(1/3:ℝ)+1 = 2/3 by norm_num,
        Real.one_rpow, Real.one_rpow, invrt_r2 hx₀]
      ring

lemma invertG (x : ℝ) (hx : 1 < x) (hb : IntervalIntegrable tailB volume (1/x) 1) :
    (∫ t in (1:ℝ)..x, G t) = - (∫ t in (1/x:ℝ)..1, tailB t) +
      3/2*(1-r x) + 3/2*(1-1/(1/x)^(1/3:ℝ)) + Real.log x := by
  have hx₀ := zero_lt_one.trans hx
  have hp : 0 < 1/x := by positivity
  have hq := (div_lt_one hx₀).mpr hx
  have hn : (0:ℝ) ∉ Set.uIcc (1/x) 1 := by
    rw [Set.uIcc_of_le hq.le]
    exact fun h => hp.not_ge h.1
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 1/x) (b := 1)
    (by norm_num : -1 < -(1/3:ℝ))
  have h₄ : IntervalIntegrable (fun t : ℝ => t^(-(4/3):ℝ)) volume (1/x) 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hn)
  have hi : IntervalIntegrable (fun t : ℝ => 1/t) volume (1/x) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hq.le]
    exact continuousOn_const.div continuousOn_id (fun _ ht => (hp.trans_le ht.1).ne')
  have hb' : IntervalIntegrable (fun t => -tailB t) volume (1/x) 1 := hb.neg
  rw [invrt_sub G hx]
  calc
    _ = ∫ t in (1/x:ℝ)..1, -tailB t + t^(-(1/3):ℝ) - (1/2)*t^(-(4/3):ℝ) + 1/t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hq.le
      intro t ht
      have h := hp.trans ht.1
      dsimp only
      rw [(invrt_pair h ht.2).2, invrt_r4 h]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hb'.add h₁).sub (h₄.const_mul (1/2))) hi,
        intervalIntegral.integral_sub (hb'.add h₁) (h₄.const_mul (1/2)),
        intervalIntegral.integral_add hb' h₁,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        integral_one_div_of_pos hp zero_lt_one, one_div_one_div,
        integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inr ⟨by norm_num, hn⟩),
        show -(1/3:ℝ)+1 = 2/3 by norm_num, show -(4/3:ℝ)+1 = -(1/3) by norm_num,
        Real.one_rpow, Real.one_rpow, invrt_r2 hx₀, Real.rpow_neg hp.le, ← one_div]
      ring

end
end PengRow

end

-- A polynomial certificate and its supporting lines.
section

namespace PengRow

noncomputable def cert (y : ℝ) : ℝ :=
  -6239/3000 + 13*y^2/12 + 109*y^5/224 + 45*y^7/224 + 131*y^8/360 -
    3*y^10/20 + 40*y^11/351 + 10505*y^14/40824

-- Use the first two terms of the odd series at s and the tangent to log at s.
private lemma cert_transfer {y s b p : ℝ} (hy : 0 < y) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hp : 0 ≤ p + 6*((1-s)/(1+s)) + 2*((1-s)/(1+s))^3 - 3*(y/s-1) - b) :
    b ≤ p - 3*Real.log y := by
  let w := (1-s)/(1+s)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs₁) (by positivity)
  have hw₁ : w < 1 := (div_lt_one (by positivity : 0 < 1+s)).mpr (by linarith only [hs])
  have e : (1+w)/(1-w) = 1/s := by
    apply (div_eq_div_iff (sub_pos.mpr hw₁).ne' hs.ne').mpr
    dsimp only [w]
    field_simp
    ring
  have h := Real.sum_range_le_log_div hw hw₁ 2
  rw [e, Real.log_div one_ne_zero hs.ne', Real.log_one] at h
  norm_num [Finset.sum_range_succ] at h
  dsimp only [w] at h
  have hys := Real.log_le_sub_one_of_pos (div_pos hy hs)
  rw [Real.log_div hy.ne' hs.ne'] at hys
  linarith only [h, hys, hp]

-- In each equality, the polynomial on the left is the tangent remainder
-- (a square times a polynomial with positive coefficients) plus the affine part.
private lemma cert_far_bound {y : ℝ} (hy : 0 < y) :
    0 ≤ cert y + ((2*y-0.561/1.05)*0.986645625 - 0.561*1.05 + slope y/2) - 3*Real.log y := by
  refine cert_transfer (s := 0.6447) hy (by norm_num) (by norm_num) ?_
  calc
    0 ≤ (y-0.6447)^2 *
        (167780787219661781811217168350492977493208849391929/62400000000000000000000000000000000000000000000000 +
         984359166620187609391915194220428111885180339/520000000000000000000000000000000000000000000*y +
         418049092606395519194556060544927626841269/208000000000000000000000000000000000000000*y^2 +
         16506512091090577642892679721659029399/14560000000000000000000000000000000000*y^3 +
         1515226145695475623697700562718679/2080000000000000000000000000000000*y^4 +
         383863043091856028054180442533/546000000000000000000000000000*y^5 +
         80184713045560638461694017/187200000000000000000000000*y^6 +
         125471412122645737491/1040000000000000000000*y^7 +
         82072352593134359/374400000000000000*y^8 +
         54724035641291/140400000000000*y^9 +
         1386120043/4320000000*y^10 +
         645007/1944000*y^11 +
         10505/40824*y^12) +
        20947489564052363018474541832725563302912176507022931/223496000000000000000000000000000000000000000000000000000*y +
        80332198698252025208735102158860673137202921002891877737632590313497/27761611154927520000000000000000000000000000000000000000000000000000000 := by positivity
    _ = _ := by unfold cert slope; ring

private lemma cert_near_one {y : ℝ} (hy : 0 < y) (hl : 0.916 ≤ y) :
    -0.249 ≤ cert y - 3*Real.log y := by
  refine cert_transfer (s := 0.916) hy (by norm_num) (by norm_num) ?_
  have ht := sub_nonneg.mpr hl
  calc
    0 ≤ (y-0.916)^2 *
        (5311453921315182102389779927408747/903797149658203125000000000000000 +
         9226970531373488706818356391077/2108860015869140625000000000000*y +
         388723472908547248282741123043/101225280761718750000000000000*y^2 +
         128357018774685408805467397/40490112304687500000000000*y^3 +
         421959224185300144810993/179956054687500000000000*y^4 +
         1555971265256291332417/809802246093750000000*y^5 +
         5185271334128830873/3701953125000000000*y^6 +
         17409017342265637/17275781250000000*y^7 +
         79986184791553/82923750000000*y^8 +
         375251516557/414618750000*y^9 +
         110178541/170100000*y^10 +
         481129/1020600*y^11 +
         10505/40824*y^12) +
        691809280463100167007871942821554363071/181098353862762451171875000000000000000*(y-0.916) +
        32884833521719852035011318466563072196866567/43456582027798891067504882812500000000000000000 := by positivity
    _ = _ := by unfold cert; ring

private lemma cert_near_two {y : ℝ} (hy : 0 < y) (hl : 0.877 ≤ y) :
    -0.366 ≤ cert y - 3*Real.log y := by
  refine cert_transfer (s := 0.877) hy (by norm_num) (by norm_num) ?_
  have ht := sub_nonneg.mpr hl
  calc
    0 ≤ (y-0.877)^2 *
        (504214111631897474259306192220607399216749/106142400000000000000000000000000000000000 +
         4370375651500122012373754907853188307/1263600000000000000000000000000000000*y +
         331137111404620684639109123284715507/106142400000000000000000000000000000*y^2 +
         27785057991272521490881502320381/10614240000000000000000000000000*y^3 +
         22567057565159108883909580753/11793600000000000000000000000*y^4 +
         21134725255918785719395189/13267800000000000000000000*y^5 +
         17358958121017488847657/15163200000000000000000*y^6 +
         14167267077976612141/17690400000000000000*y^7 +
         17216267201341633/21228480000000000*y^8 +
         21447332270629/26535600000000*y^9 +
         1615940029/2721600000*y^10 +
         1842577/4082400*y^11 +
         10505/40824*y^12) +
        104778926770852888578130736271716285853634814719/46543442400000000000000000000000000000000000000*(y-0.877) +
        525960030209017263770531005188173591722931871042400661/701910470928139200000000000000000000000000000000000000000 := by positivity
    _ = _ := by unfold cert; ring

private lemma cert_near_three {y : ℝ} (hy : 0 < y) (hl : 0.793 ≤ y) :
    -0.45 ≤ cert y - 3*Real.log y := by
  refine cert_transfer (s := 0.796) hy (by norm_num) (by norm_num) ?_
  have ht := sub_nonneg.mpr hl
  calc
    0 ≤ (y-0.796)^2 *
        (20518752774625335720724490277849469/6326580047607421875000000000000000 +
         4638019903921875038560178336287/2108860015869140625000000000000*y +
         214293208203839460990604314443/101225280761718750000000000000*y^2 +
         74827549854967311460666087/40490112304687500000000000*y^3 +
         234338751880369010386513/179956054687500000000000*y^4 +
         909553070980836853387/809802246093750000000*y^5 +
         2838918970587551713/3701953125000000000*y^6 +
         8140668079585687/17275781250000000*y^7 +
         45439154796913/82923750000000*y^8 +
         262492800487/414618750000*y^9 +
         83201701/170100000*y^10 +
         418099/1020600*y^11 +
         10505/40824*y^12) +
        143999063781172053146722472526846391/157373678684234619140625000000000000000*(y-0.793) +
        7436219513179667343182799765608156760383604649/14245284257392752170562744140625000000000000000000 := by positivity
    _ = _ := by unfold cert; ring

private lemma cert_d_bound {v z b : ℝ} (hv : 0 < v) (hvz : v ≤ z) (hz : z ≤ 1)
    (hb₀ : 0 ≤ b) (hb : b ≤ 1/2) (hvb : b*v^2 ≤ v - 561/1000) : b ≤ d z := by
  have hz₀ := hv.trans_le hvz
  have he : b*(z+v) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show z+v ≤ 2 by linarith only [hvz, hz]) hb₀
    linarith only [hb, h]
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ (by positivity : 0 < z^2)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hvz) (sub_nonneg.mpr he), hvb]

private lemma cert_near {x y : ℝ} (hx : 1 ≤ x) (hx₂ : x ≤ 2) (hy : 0 < y)
    (hy₃ : y^3 = 1/x) :
    0 ≤ cert y - 3*Real.log y + 2*y^2*d ((min (x-1) (1/x))^(1/3 : ℝ)) := by
  let z := (min (x-1) (1/x))^(1/3 : ℝ)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hmin : 0 ≤ min (x-1) (1/x) := le_min (sub_nonneg.mpr hx) (by positivity)
  have hz : z ≤ 1 := Real.rpow_le_one hmin
    ((min_le_right _ _).trans ((div_le_one hx₀).mpr hx)) (by norm_num)
  have hyl (p : ℝ) (h : p^3*x ≤ 1) : p ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hy.le
    rw [hy₃]
    exact (le_div_iff₀ hx₀).mpr h
  have hzl (v : ℝ) (h : v^3 ≤ x-1) (hv : v^3 ≤ 1/2) : v ≤ z := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Real.rpow_nonneg hmin _)
    rw [show z^3 = min (x-1) (1/x) from root_three hmin]
    exact le_min h (hv.trans (one_div_le_one_div_of_le hx₀ hx₂))
  have finish {p b c : ℝ} (hp : 0 ≤ p) (hpy : p ≤ y) (hb : 0 ≤ b) (hbz : b ≤ d z)
      (hc : c ≤ cert y - 3*Real.log y) (h : 0 ≤ c + 2*p^2*b) :
      0 ≤ cert y - 3*Real.log y + 2*y^2*d z := by
    have hm := mul_le_mul (pow_le_pow_left₀ hp hpy 2) hbz hb (sq_nonneg _)
    linarith only [h, hm, hc]
  rcases le_total x 1.3 with h₁ | h₁
  · have hl := hyl 0.916 (by linarith only [h₁])
    have hd : 3/20 ≤ d z := le_max_left _ _
    exact finish (by norm_num) hl (by norm_num) hd (cert_near_one hy hl) (by norm_num)
  rcases le_total x 1.48 with h₂ | h₂
  · have hl := hyl 0.877 (by linarith only [h₂])
    have hv := hzl 0.669 (by linarith only [h₁]) (by norm_num)
    have hd : 0.24 ≤ d z := cert_d_bound (by norm_num) hv hz (by norm_num)
      (by norm_num) (by norm_num)
    exact finish (by norm_num) hl (by norm_num) hd (cert_near_two hy hl) (by norm_num)
  have hl := hyl 0.793 (by linarith only [hx₂])
  have hv := hzl 0.782 (by linarith only [h₂]) (by norm_num)
  have hd : 0.36 ≤ d z := cert_d_bound (by norm_num) hv hz (by norm_num)
    (by norm_num) (by norm_num)
  exact finish (by norm_num) hl (by norm_num) hd (cert_near_three hy hl) (by norm_num)

lemma support_cert (x : ℝ) (hx : 1 ≤ x) :
    let y := (1/x)^(1/3 : ℝ)
    0 ≤ r x * (cert y - 3*Real.log y) + lower x := by
  intro y
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hy₂ : y^2 = r x := by
    dsimp only [y]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1/x),
      show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num,
      Real.div_rpow (by norm_num) hx₀.le, Real.one_rpow, r]
  dsimp only [lower]
  split
  next hx₂ =>
    have hn := cert_near hx hx₂ hy (root_three (by positivity))
    rw [← hy₂]
    linarith only [mul_nonneg (sq_nonneg y) hn]
  next =>
    have he := le_max_right (0 : ℝ) ((2*y-0.561/1.05)*0.986645625 - 0.561*1.05 + slope y/2)
    rw [← mul_add]
    refine mul_nonneg (by rw [← hy₂]; exact sq_nonneg _) ?_
    have h := cert_far_bound hy
    dsimp only [y] at h he ⊢
    linarith only [h, he]

end PengRow

end

section

open MeasureTheory

namespace PengRow

-- Multiplying z^3 + z^(-5) ≥ 31/16 by z^5 gives this degree-eight polynomial.
-- Its tangent at 1.06588 has positive slope and positive intercept.
private lemma tl_eight {z : ℝ} (hz : 0 < z) : 0 ≤ z^8 - 31/16*z^5 + 1 := by
  calc
    0 ≤ (z-1.06588)^2 * (z^6 + 26647/12500*z^5 + 2130187827/625000000*z^4 +
        11352678967023/3906250000000*z^3 + 181510393074886881/78125000000000000*z^2 +
        8061311528405000904021/4882812500000000000000*z +
        214820356852783680844127703/244140625000000000000000000) +
        70538308773548224240262763/762939453125000000000000000000*z +
        51987571801390667195360878642873/152587890625000000000000000000000000 := by positivity
    _ = _ := by ring

private lemma tl_tangent {t : ℝ} (ht : 0 < t) :
    15/16-t ≤ 1/(1+t)^(5/3 : ℝ) := by
  let z := (1+t)^(1/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos (by positivity) _
  have hz₃ : z^3 = 1+t := root_three (by positivity)
  have hz₅ : z^5 = (1+t)^(5/3 : ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+t),
      show (1/3 : ℝ) * (↑(5 : ℕ) : ℝ) = 5/3 by norm_num]
  rw [← hz₅]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [tl_eight hz, congrArg (fun u : ℝ => u*z^5) hz₃]

private lemma tl_loss {v : ℝ} (hv : 0 < v) :
    v^5*(15/16-v^3)/2 ≤ loss (v^3) := by
  have hv₃ := pow_pos hv 3
  have h : (v^3)^(5/3 : ℝ) = v^5 := by
    rw [← Real.rpow_natCast_mul hv.le,
      show (↑(3 : ℕ) : ℝ) * (5/3 : ℝ) = 5 by norm_num, Real.rpow_ofNat]
  rw [loss, Real.div_rpow hv₃.le (by positivity), h, div_eq_mul_one_div (v^5)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tl_tangent hv₃) (pow_nonneg hv.le _)) (by norm_num)

-- Lower bound for the combined integrand after t = v^3, including the factor 3v^2.
private noncomputable def tl_floor (a v : ℝ) : ℝ :=
  3*(11/9*(v^3 + a*v^1) + 5/18*(v^6 + a*v^4) + 185/243*(v^9 + a*v^7) +
    55/243*(v^12 + a*v^10) + 4202/6561*(v^15 + a*v^13)) +
  (3/2*(1+a))*(15/16*v^6 - v^9)

private lemma tl_floor_le {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hu : v^3 < 1) :
    tl_floor a v ≤ (tailA (v^3) + a*tailB (v^3))*(3*v^2) := by
  have hv₃ := pow_pos hv 3
  have hr : r (v^3) = 1/v^2 := by
    rw [r, ← Real.rpow_natCast_mul hv.le,
      show (↑(3 : ℕ) : ℝ) * (2/3 : ℝ) = 2 by norm_num, Real.rpow_ofNat]
  have hp : (v^3)^(-(1/3 : ℝ)) = 1/v := by
    rw [Real.rpow_neg hv₃.le, ← Real.rpow_natCast_mul hv.le,
      show (↑(3 : ℕ) : ℝ) * (1/3 : ℝ) = 1 by norm_num, Real.rpow_one, one_div]
  let b := 11/9*v^3 + 5/18*(v^3)^2 + 185/243*(v^3)^3 + 55/243*(v^3)^4 +
    4202/6561*(v^3)^5
  have hb : b ≤ excess (v^3) := by
    dsimp only [b, excess]
    linarith only [W_bound hv₃ hu]
  have he := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/v^2 + a*(1/v^2)^2)
  have hl := mul_le_mul_of_nonneg_left (tl_loss hv) (by positivity : 0 ≤ 1/v + a*(1/v))
  calc
    _ = ((1/v^2 + a*(1/v^2)^2)*b + (1/v + a*(1/v))*(v^5*(15/16-v^3)/2))*(3*v^2) := by
      dsimp only [b, tl_floor]
      field_simp
    _ ≤ ((1/v^2 + a*(1/v^2)^2)*excess (v^3) + (1/v + a*(1/v))*loss (v^3))*(3*v^2) :=
      mul_le_mul_of_nonneg_right (add_le_add he hl) (by positivity)
    _ = _ := by rw [tailA, tailB, hr, hp]; ring

private lemma tl_floor_integral (y : ℝ) :
    (∫ v in (0 : ℝ)..y, tl_floor (y^2) v) = y^2*(cert y + 6239/3000 + 5/3*y^2) := by
  unfold tl_floor cert
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_sub, integral_pow]
  norm_num
  ring

private lemma tl_cube {f : ℝ → ℝ} {y : ℝ} (hf : IntervalIntegrable f volume 0 (y^3)) :
    IntervalIntegrable (fun v => f (v^3)*(3*v^2)) volume 0 y ∧
    (∫ v in (0 : ℝ)..y, f (v^3)*(3*v^2)) = ∫ t in (0 : ℝ)..(y^3), f t := by
  let h (v : ℝ) := v^3
  let h' (v : ℝ) := 3*v^2
  have hc : ContinuousOn h (Set.uIcc 0 y) := (continuous_pow 3).continuousOn
  have hd : ∀ v ∈ Set.Ioo (min 0 y) (max 0 y), HasDerivAt h (h' v) v := by
    intro v _
    simpa [h, h'] using hasDerivAt_pow 3 v
  have hp : ∀ v ∈ Set.Ioo (min 0 y) (max 0 y), 0 ≤ h' v := by
    intro v _
    dsimp only [h']
    positivity
  have hi := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := f) hc hd hp
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := f) hc hd hp
  rw [show h 0 = 0 by norm_num [h]] at hi he
  exact ⟨hi.mpr hf, he⟩

lemma tail_lower (x : ℝ) (hx : 1 < x)
    (ha : IntervalIntegrable tailA volume 0 (1/x))
    (hb : IntervalIntegrable tailB volume 0 (1/x)) :
    let y := (1/x)^(1/3 : ℝ)
    r x*(cert y + 6239/3000 + 5/3*r x) ≤
      (∫ t in (0 : ℝ)..1/x, tailA t) + r x*(∫ t in (0 : ℝ)..1/x, tailB t) := by
  intro y
  have hx₀ := zero_lt_one.trans hx
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hy₃ : y^3 = 1/x := root_three (by positivity)
  have hy₂ : y^2 = r x := by
    dsimp only [y]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1/x),
      show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num,
      Real.div_rpow (by norm_num) hx₀.le, Real.one_rpow, r]
  let f (t : ℝ) := tailA t + r x*tailB t
  have hf : IntervalIntegrable f volume 0 (y^3) := by
    rw [hy₃]
    exact ha.add (hb.const_mul _)
  obtain ⟨hi, he⟩ := tl_cube hf
  have hc : Continuous (tl_floor (r x)) := by unfold tl_floor; fun_prop
  calc
    _ = ∫ v in (0 : ℝ)..y, tl_floor (r x) v := by rw [← hy₂, tl_floor_integral]
    _ ≤ ∫ v in (0 : ℝ)..y, f (v^3)*(3*v^2) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hy.le (hc.intervalIntegrable _ _) hi ?_
      intro v hv
      have hv₃ := pow_le_pow_left₀ hv.1.le hv.2.le 3
      rw [hy₃] at hv₃
      exact tl_floor_le (by rw [← hy₂]; exact sq_nonneg _) hv.1
        (hv₃.trans_lt ((div_lt_one hx₀).mpr hx))
    _ = _ := by
      rw [he, hy₃]
      dsimp only [f]
      rw [intervalIntegral.integral_add ha (hb.const_mul _), intervalIntegral.integral_const_mul]

end PengRow

end

section

open Set MeasureTheory
namespace PengRow
noncomputable section

private lemma tail_formula {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    tailA t = Q t - P t - 1/2*r t + 2*t^(-(1/3):ℝ) - F t ∧
    tailB t = Tgap t + t^(-(1/3):ℝ) - regJ t + regK t - P t := by
  let z := t^(1/3:ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos ht _
  have hz₁ : t^(1/3:ℝ) = z := rfl
  have hz₂ : z^2 = t^(2/3:ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hz₃ : z^3 = t := root_three ht.le
  have hr : r t = 1/z^2 := by rw [r, hz₂]
  have hn : t^(-(1/3):ℝ) = 1/z := by rw [Real.rpow_neg ht.le, hz₁, one_div]
  unfold tailA tailB excess Q P F m Tgap U V regJ regK
  rw [flip_loss ht hu.le, hr, hn, hz₁, ← hz₃]
  constructor <;> field_simp <;> ring

private lemma neg13_int : IntervalIntegrable (fun t : ℝ => t^(-(1/3):ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

private lemma neg13_sum : (∫ t in (0:ℝ)..1, t^(-(1/3):ℝ)) = 3/2 := by
  rw [integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

private lemma r_sum01 : (∫ t in (0:ℝ)..1, r t) = 3 := by
  have he : (∫ t in (0:ℝ)..1, r t) = ∫ t in (0:ℝ)..1, t^(-(2/3):ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    exact fun _ ht => (neg23_eq ht.1.le).symm
  rw [he, integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

lemma tailA_int : IntervalIntegrable tailA volume 0 1 := by
  refine (((((Q_int 1 zero_le_one).sub (P_int 1 zero_le_one)).sub
    (r_int01.const_mul (1/2))).add (neg13_int.const_mul 2)).sub (F_int 1 zero_le_one)).congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  exact fun _ ht => (tail_formula ht.1 ht.2).1.symm

lemma tailB_int : IntervalIntegrable tailB volume 0 1 := by
  refine ((((Tgap_int.add neg13_int).sub (regJ_int k_bound)).add regK_int).sub
    (P_int 1 zero_le_one)).congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  exact fun _ ht => (tail_formula ht.1 ht.2).2.symm

lemma tailA_one :
    (∫ t in (0:ℝ)..1, F t) - (∫ t in (0:ℝ)..1, tailA t) = -3/2 := by
  have hp := P_int 1 zero_le_one
  have hq := Q_int 1 zero_le_one
  have hr := r_int01.const_mul (1/2)
  have hn := neg13_int.const_mul 2
  have he : (∫ t in (0:ℝ)..1, tailA t) =
      ∫ t in (0:ℝ)..1, Q t - P t - 1/2*r t + 2*t^(-(1/3):ℝ) - F t := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    exact fun _ ht => (tail_formula ht.1 ht.2).1
  rw [he, intervalIntegral.integral_sub (((hq.sub hp).sub hr).add hn) (F_int 1 zero_le_one),
    intervalIntegral.integral_add ((hq.sub hp).sub hr) hn, intervalIntegral.integral_sub (hq.sub hp) hr,
    intervalIntegral.integral_sub hq hp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, neg13_sum, r_sum01, F_formula 1 zero_le_one]
  linarith only [l_half, pq_eq]

lemma tailB_one :
    -(1.913:ℝ) ≤ (∫ t in (0:ℝ)..1, G t) - (∫ t in (0:ℝ)..1, tailB t) := by
  have hi := Tgap_int.add neg13_int
  have hj := regJ_int k_bound
  have he : (∫ t in (0:ℝ)..1, tailB t) =
      ∫ t in (0:ℝ)..1, Tgap t + t^(-(1/3):ℝ) - regJ t + regK t - P t := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    exact fun _ ht => (tail_formula ht.1 ht.2).2
  rw [he, intervalIntegral.integral_sub ((hi.sub hj).add regK_int) (P_int 1 zero_le_one),
    intervalIntegral.integral_add (hi.sub hj) regK_int, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_add Tgap_int neg13_int, Tgap_one, neg13_sum, G_formula 1 zero_le_one]
  linarith only [uv_one, pq_eq, beta_lower, anchorK (k_int 1 zero_le_one),
    anchorJ k_bound (R_int 1 zero_le_one) (g_int 1 zero_le_one)]

end
end PengRow

end

-- Combination of the two estimates with the bounds for the finite sums.
open MeasureTheory
namespace PengRow

/-- Cancel the singular term before applying the polynomial estimate. -/
lemma continuous_margin (x : ℝ) (hx : 1 < x) :
    r x * (1+r x)/6 ≤
      (∫ t in (0 : ℝ)..x, F t) + r x * (∫ t in (0 : ℝ)..x, G t) + lower x := by
  let q := 1/x
  let y := q^(1/3:ℝ)
  have hx₀ := zero_lt_one.trans hx
  have hq : 0 < q := one_div_pos.mpr hx₀
  have hu : q < 1 := (div_lt_one hx₀).mpr hx
  have hy : 0 < y := Real.rpow_pos_of_pos hq _
  have hr : 0 ≤ r x := by unfold r; positivity
  have hy₂ : y^2 = r x := by
    dsimp only [y,q]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1/x),
      show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num,
      Real.div_rpow (by norm_num) hx₀.le, Real.one_rpow, r]
  have hcancel : r x * (1/y) = y := by rw [← hy₂]; field_simp
  have hlog : Real.log x = -3 * Real.log y := by
    unfold y q
    rw [Real.log_rpow (by positivity), one_div x, Real.log_inv]
    ring
  have h₁ : Set.uIcc 0 q ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le hq.le, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hu.le
  have ha := tailA_int.mono_set h₁
  have hb := tailB_int.mono_set h₁
  have ha' := ha.symm.trans tailA_int
  have hb' := hb.symm.trans tailB_int
  have hf := F_int 1 zero_le_one
  have hg := G_int 1 zero_le_one
  have hF : (∫ t in (0 : ℝ)..x, F t) =
      3/2*y - 3*r x + (∫ t in (0:ℝ)..q, tailA t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf (hf.symm.trans (F_int x hx₀.le)),
      invertF x hx ha']
    linarith only [tailA_one, intervalIntegral.integral_add_adjacent_intervals ha ha']
  have hG : -(1.913:ℝ) + 3 - 3/2*r x - 3/2*(1/y) - 3*Real.log y +
      (∫ t in (0:ℝ)..q, tailB t) ≤ (∫ t in (0:ℝ)..x, G t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg (hg.symm.trans (G_int x hx₀.le)),
      invertG x hx hb', hlog]
    linarith only [tailB_one, intervalIntegral.integral_add_adjacent_intervals hb hb']
  have hm := tail_lower x hx ha hb
  have hc := support_cert x hx.le
  dsimp only at hm hc
  linarith only [hm, hc, hF, hcancel, mul_le_mul_of_nonneg_left hG hr]

end PengRow

open PengRow

theorem OMA.solution : OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H1 := by
  exact all_rows endpoint continuous_margin
    (fun i N hi hN => ⟨q_error i N hi hN, k_error i N hi hN⟩)
    (reverse_errors k_anti k_bound)
