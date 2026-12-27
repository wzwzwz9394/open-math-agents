import OMAReductions.R_three_equal_sums_of_cubes_R3
import Mathlib

/-!
Center the outer cube partners at y = b - l, where l = (d-e)/2 and r = (d+e)/2.
The central base t-1 then equals z*y + l^3/3 with z = l*y+l^2-r^2.
In particular the two residual tests below have finite ranges for each l.
For each correction the admissible r divide an explicit positive integer.
The key obstruction is the exact resonance r = z^2 for nonnegative z:
substitution would put z strictly between 2*l^2 and 2*l^2+1.

Source: Applegate and Pratt, arXiv:2609.20505, Conjecture 5.2.
Credit: @kumagi
-/

namespace OMA.R_three_equal_sums_of_cubes_R3_H2_R1

/-- Negative correction. Here x = -z and the range for r is much shorter. -/
def H1 : Prop :=
  ∀ l r x : ℤ, 3 ≤ l → 3*l < r → 1500 < r+l → (r+l)%6 = 1 → (r-l)%6 = 1 →
    2*r^5 < l^8 → 0 < x → 3*x*r < l^3 → l ∣ r^2-x →
    r ∣ (l^4+3*x*(l^2+x))^2 + 3*l^2 →
    let u := r^2-l^2-x
    0 < l^4-3*x*u →
    (l^4-3*x*u)^2 + 3*l^2 ≠ 3*r*(3*u^2+r^2*l^2)

/-- Nonnegative correction, strictly below the square root of r. -/
def H2 : Prop :=
  ∀ l r z : ℤ, 3 ≤ l → 3*l < r → 1500 < r+l → (r+l)%6 = 1 → (r-l)%6 = 1 →
    r^3 < 2*l^8 → 0 ≤ z → z^2 < r → l ∣ r^2+z →
    r ∣ (l^4+3*z*(z-l^2))^2 + 3*l^2 →
    let u := r^2-l^2+z
    (l^4+3*z*u)^2 + 3*l^2 ≠ 3*r*(3*u^2+r^2*l^2)

lemma no_resonance {l z : ℤ} (hl : 3 ≤ l) (hz : l^2 ≤ z)
    (he : 3*z^5*(z-2*l^2) = 6*l^2*z*(z-l^2)+l^6+3) : False := by
  have hl2 : 9 ≤ l^2 := by nlinarith
  have zp : 0 < z := by omega
  have hm : 0 < 3*z^5 := by positivity
  have h : 2*l^2 < z := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h)
    have h₂ := mul_nonneg (show 0 ≤ 6*l^2*z by positivity) (sub_nonneg.mpr hz)
    linarith [show 0 < l^6 by positivity]
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ z-2*l^2 by omega) hm.le
  have h₂ := mul_le_mul_of_nonneg_right hz (show 0 ≤ z^2 by positivity)
  have h₃ := pow_le_pow_left₀ (sq_nonneg l) hz 3
  have h₄ := mul_le_mul_of_nonneg_right (show 4 ≤ z^2 by nlinarith)
    (show 0 ≤ z^3 by positivity)
  have h₅ := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ z by omega) 3
  linarith only [he, h₁, h₂, h₃, h₄, h₅, show 0 ≤ l^4*z by positivity]


lemma below_sqrt {l r y z : ℤ} (hl : 3 ≤ l) (hr : 3*l < r) (hy : r < y)
    (hz : 0 ≤ z) (hc : z = l*y+l^2-r^2)
    (he : (3*z*y+l^3)^2+3 = 3*r*(3*y^2+r^2)) : z^2 < r := by
  have lp : 0 < l := by omega
  have rp : 0 < r := by omega
  have yp : 0 < y := by omega
  have hu : 3*r^2 < 4*l*y := by nlinarith
  by_contra! h
  have zp : 0 < z := lt_of_le_of_ne hz (by intro e; subst z; nlinarith)
  have hs : 0 ≤ (z^2-r)*y^2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)
  have hzsmall : z*l^2 < r := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 3*r^2 by positivity)
    linarith only [he, hs, mul_lt_mul_of_pos_left hu (show 0 < z*l^2 by positivity),
      show 0 ≤ z*l^3*y by positivity, show 0 ≤ l^6 by positivity]
  have hzl : l^2 < z := by
    apply lt_of_mul_lt_mul_left _ zp.le
    linarith
  obtain hlt | heq := h.lt_or_eq
  · have h₁ := mul_le_mul_of_nonneg_right (show r+1 ≤ z^2 by omega) (sq_nonneg y)
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 3*r^2 by positivity) hu.le 2
    have hrl : l^2 ≤ r := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (sq_nonneg l)]
    have h₃ := mul_le_mul_of_nonneg_right hrl (sq_nonneg y)
    have h₅ : 3*y^2 < r^3 := by
      linarith only [he, h₁, show 0 ≤ z*l^3*y by positivity, show 0 ≤ l^6 by positivity]
    linarith only [h₂, h₃, mul_lt_mul_of_pos_left h₅ rp, show 0 ≤ r^4 by positivity]
  · apply no_resonance hl hzl.le
    rw [heq] at he hc
    linear_combination -he - 6*z*l^2*hc


lemma positive_bound {l r y z : ℤ} (hl : 3 ≤ l) (hr : 3*l < r) (hy : r < y)
    (hz : 0 ≤ z) (hc : z = l*y+l^2-r^2)
    (he : (3*z*y+l^3)^2+3 = 3*r*(3*y^2+r^2)) :
    z^2 < r ∧ r^3 < 2*l^8 := by
  have hs := below_sqrt hl hr hy hz hc he
  refine ⟨hs, ?_⟩
  have lp : 0 < l := by omega
  have rp : 0 < r := by omega
  have hu : 3*r^2 < 4*l*y := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right (show z^2+1 ≤ r by omega) (sq_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_right (show z^2+1 ≤ r by omega) (show 0 ≤ l^6 by positivity)
  have h₃ := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) hl 6
  have h₄ : y^2 ≤ r*l^6 := by
    linarith only [he, h₁, h₂, h₃, sq_nonneg (4*y-3*z*l^3), sq_nonneg y,
      show 0 ≤ r^3 by positivity, show 0 ≤ z^2*l^6 by positivity]
  apply lt_of_mul_lt_mul_left _ rp.le
  linarith only [pow_lt_pow_left₀ hu (show 0 ≤ 3*r^2 by positivity) (by decide : (2:ℕ) ≠ 0),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg l), show 0 ≤ r*l^8 by positivity]


lemma negative_bound {l r y x : ℤ} (hl : 3 ≤ l) (hr : 3*l < r) (hy : r < y)
    (hx : 0 < x) (hc : -x = l*y+l^2-r^2) (hp : 0 < l^3-3*x*y)
    (he : (l^3-3*x*y)^2+3 = 3*r*(3*y^2+r^2)) :
    3*x*r < l^3 ∧ 2*r^5 < l^8 := by
  have lp : 0 < l := by omega
  have rp : 0 < r := by omega
  have yp : 0 < y := by omega
  have hx₁ : 3*x*r < l^3 := by nlinarith
  refine ⟨hx₁, ?_⟩
  have hx₂ : x < l^2 := by
    apply lt_of_mul_lt_mul_right _ rp.le
    linarith only [hx₁, mul_lt_mul_of_pos_right hr (show 0 < l^2 by positivity),
      show 0 < x*r by positivity, show 0 < l^3 by positivity]
  have hu : 3*r^2 < 4*l*y := by nlinarith
  have h₁ := pow_lt_pow_left₀ (show l^3-3*x*y < l^3 by nlinarith) hp.le (by decide : (2:ℕ) ≠ 0)
  have h₂ := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) hl 6
  have h₃ : 9*r*y^2 < 2*l^6 := by linarith only [he, h₁, h₂, show 0 < r^3 by positivity]
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 3*r^2 by positivity) hu.le 2
  linarith only [mul_le_mul_of_nonneg_left h₄ rp.le, mul_lt_mul_of_pos_left h₃ (show 0 < l^2 by positivity), show 0 ≤ l^8 by positivity]


lemma divisor_test {l r z u : ℤ} (hu : u = r^2-l^2+z)
    (he : (l^4+3*z*u)^2 + 3*l^2 = 3*r*(3*u^2+r^2*l^2)) :
    r ∣ (l^4+3*z*(z-l^2))^2 + 3*l^2 := by
  refine ⟨3*(3*u^2+r^2*l^2) - 3*z*r*(2*l^4+3*z*(u+z-l^2)), ?_⟩
  subst u
  linear_combination he

lemma centered (h₁ : H1) (h₂ : H2) (l r y : ℤ)
    (hl : 3 ≤ l) (hr : 3*l < r) (hy : r < y) (hd : 1500 < r+l)
    (ha : (r+l)%6 = 1) (hb : (r-l)%6 = 1)
    (hp : 0 < 3*(l*y+l^2-r^2)*y+l^3)
    (he : (3*(l*y+l^2-r^2)*y+l^3)^2+3 = 3*r*(3*y^2+r^2)) : False := by
  let z := l*y+l^2-r^2
  have hu : l*y = r^2-l^2+z := by dsimp [z]; ring
  have hv : (l^4+3*z*(l*y))^2 + 3*l^2 = 3*r*(3*(l*y)^2+r^2*l^2) := by
    dsimp [z]
    linear_combination l^2*he
  have hdv := divisor_test hu hv
  rcases lt_or_ge z 0 with hn | hn
  · have hc : -(-z) = l*y+l^2-r^2 := neg_neg _
    have hp' : 0 < l^3-3*(-z)*y := by change 0 < 3*z*y+l^3 at hp; linarith
    have he' : (l^3-3*(-z)*y)^2+3 = 3*r*(3*y^2+r^2) := by
      rw [show l^3-3*(-z)*y = 3*z*y+l^3 by ring]
      exact he
    obtain ⟨hx, hbnd⟩ := negative_bound hl hr hy (neg_pos.mpr hn) hc hp' he'
    have hdiv : l ∣ r^2-(-z) := ⟨y+l, by linarith only [hu]⟩
    have ht : r ∣ (l^4+3*(-z)*(l^2+(-z)))^2 + 3*l^2 := by
      rw [show 3*(-z)*(l^2+(-z)) = 3*z*(z-l^2) by ring]
      exact hdv
    have hs := h₁ l r (-z) hl hr hd ha hb hbnd (neg_pos.mpr hn) hx hdiv ht
    dsimp only at hs
    rw [show r^2-l^2-(-z) = l*y by linarith only [hu]] at hs
    apply hs
    · linarith only [mul_pos (show 0 < l by omega) hp']
    · rw [show l^4-3*(-z)*(l*y) = l^4+3*z*(l*y) by ring]
      exact hv
  · obtain ⟨hs, hbnd⟩ := positive_bound hl hr hy hn rfl he
    have hdiv : l ∣ r^2+z := ⟨y+l, by linarith only [hu]⟩
    have ht := h₂ l r z hl hr hd ha hb hbnd hn hs hdiv hdv
    dsimp only at ht
    rw [← hu] at ht
    exact ht hv


theorem main : H1 → H2 → OMA.R_three_equal_sums_of_cubes_R3.H2 := by
  intro h₁ h₂ d e b hd _ hde hed hd6 he6 hb hlt heq
  change (b+e)^3-b^3 < b^3-(b-d)^3 at hlt
  change (b^3-(b-d)^3-((b+e)^3-b^3)+3)^2+3-12*(b^3-(b-d)^3) = 0 at heq
  let l := (d-e)/2
  let r := (d+e)/2
  let y := b-l
  have hd' : d = r+l := by dsimp [r,l]; omega
  have he' : e = r-l := by dsimp [r,l]; omega
  have hb' : b = y+l := by dsimp [y]; ring
  apply centered h₁ h₂ l r y (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  · rw [hd', he', hb'] at hlt
    linarith only [hlt]
  · rw [hd', he', hb'] at heq
    linarith only [heq]

end OMA.R_three_equal_sums_of_cubes_R3_H2_R1
