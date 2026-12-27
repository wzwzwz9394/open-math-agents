import OMAStatements.S_oeis_a258024
import Mathlib

-- Reduction oeis-a258024.R2 of A258024: Natural numbers n such that the iteration of the function floor(tan(k)) applied to n eventually reaches [the fixed point] 1 (or an
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258024_R2


-- Source: https://oeis.org/A258024
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381155
-- Credit: @dchaplinsky for the block classification and binary scan.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380879
-- Credit: @dchaplinsky for the binary splitting proof.
/- A rational enclosure by binary splitting of paired arctangent terms.
The second component stores the product of the odd denominators. -/
namespace CollisionBound
open Finset Real Filter
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA11545.conjecture1.R1.H2.R1.lean#L37-L48 (via LTS Wiki)
-- Credit: @sturdy4days for the alternating-series bracket and decimal-block criterion.
private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2*k+1), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1)) := by
  let f (i : ℕ) := x^(2*i+1) / (2*i+1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega)) (by positivity)
      (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hsum := (Real.hasSum_arctan (x:=x) (by simp [Real.norm_eq_abs,abs_of_nonneg hx,hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc] using hsum
  exact ⟨hanti.alternating_series_le_tendsto hlim k, hanti.tendsto_le_alternating_series hlim k⟩

private theorem paired (q : ℝ) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * ((1/q)^(2*i+1)/(2*i+1))) =
      ∑ i ∈ range k, ((1/q)^(4*i+1)/(1+4*i) - (1/q)^(4*i+3)/(1+4*i+2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [pow_succ (-1:ℝ) (2*k), (even_two.mul_right k).neg_one_pow]
    push_cast
    rw [show 2*(2*k)+1 = 4*k+1 by omega, show 2*(2*k+1)+1 = 4*k+3 by omega]
    ring

section
variable (tree : ℕ → ℕ → ℕ → ℕ × ℕ)
variable (base : ∀ q d, tree q 0 d = (q^2*(d+2)-d, d*(d+2)))
variable (next : ∀ q i d, tree q (i+1) d =
    let l := tree q i d
    let r := tree q i (d+4*2^i)
    (l.1*r.2*q^(4*2^i)+r.1*l.2,l.2*r.2))

include base next in
theorem binary_eval (q h d : ℕ) (hq : 1 < q) (hd : 0 < d) :
    0 < (tree q h d).2 ∧
    (∑ i ∈ range (2^h), ((1/(q:ℝ))^(4*i+1)/(d+4*i) - (1/(q:ℝ))^(4*i+3)/(d+4*i+2))) =
      (q:ℝ)*(tree q h d).1 / ((tree q h d).2*(q:ℝ)^(4*2^h)) := by
  have qp : (0:ℝ) < q := by positivity
  have dp : (0:ℝ) < d := by positivity
  induction h generalizing d with
  | zero =>
    rw [base]
    have hs : d ≤ q^2*(d+2) := le_trans (by omega : d ≤ d+2)
      (Nat.le_mul_of_pos_left _ (by positivity))
    constructor
    · exact Nat.mul_pos hd (by omega)
    simp only [pow_zero, sum_range_one, zero_add, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_one]
    field_simp
  | succ h ih =>
    obtain ⟨hl, il⟩ := ih d hd dp
    obtain ⟨hr, ir⟩ := ih (d+4*2^h) (by omega) (by positivity)
    rw [next]
    dsimp only
    refine ⟨Nat.mul_pos hl hr, ?_⟩
    have split : 2^(h+1) = 2^h+2^h := by rw [pow_succ]; omega
    rw [split, sum_range_add, il]
    have tail :
        (∑ i ∈ range (2^h), ((1/(q:ℝ))^(4*(2^h+i)+1)/(d+4*↑(2^h+i : ℕ)) -
          (1/(q:ℝ))^(4*(2^h+i)+3)/(d+4*↑(2^h+i : ℕ)+2))) =
          (q:ℝ)*(tree q h (d+4*2^h)).1 /
            ((tree q h (d+4*2^h)).2*(q:ℝ)^(4*2^h)) / (q:ℝ)^(4*2^h) := by
      rw [← ir, sum_div]
      apply sum_congr rfl
      intro i _
      rw [show 4*(2^h+i)+1 = (4*i+1)+4*2^h by ring,
          show 4*(2^h+i)+3 = (4*i+3)+4*2^h by ring, pow_add, pow_add]
      push_cast
      rw [show (d:ℝ)+4*(2^h+i) = (d+4*2^h)+4*i by ring, one_div, inv_pow, inv_pow, inv_pow]
      ring
    rw [tail, Nat.mul_add, pow_add]
    have lp : (0:ℝ) < (tree q h d).2 := by exact_mod_cast hl
    have rp : (0:ℝ) < (tree q h (d+4*2^h)).2 := by exact_mod_cast hr
    push_cast
    field_simp

private theorem floor_bounds (x d S v : ℕ) (hd : 0 < d) (he : S*x/d = v) :
    (v:ℝ) ≤ S*((x:ℝ)/d) ∧ S*((x:ℝ)/d) < v+1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc, le_div_iff₀ hp, div_lt_iff₀ hp]
  subst v
  constructor
  · exact_mod_cast Nat.div_mul_le_self (S*x) d
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (S*x/d))

include base next in
theorem atan_cell (q h S v : ℕ) (hq : 1 < q) (size : S ≤ q^(4*2^h))
    (hv : S*(q*(tree q h 1).1)/((tree q h 1).2*q^(4*2^h)) = v) :
    (v:ℝ) ≤ S*arctan (1/(q:ℝ)) ∧ S*arctan (1/(q:ℝ)) ≤ v+2 := by
  have qp : (0:ℝ) < q := by positivity
  have q1 : (1:ℝ) < q := by exact_mod_cast hq
  have bound := atan_bounds (show (0:ℝ) ≤ 1/q by positivity) ((div_lt_one qp).mpr q1) (2^h)
  obtain ⟨hd,hs⟩ := binary_eval tree base next q h 1 hq (by decide)
  rw [sum_range_succ, paired, (even_two.mul_right (2^h)).neg_one_pow] at bound
  simp only [Nat.cast_one] at hs
  rw [hs] at bound
  have hit := floor_bounds _ _ _ _ (by exact Nat.mul_pos hd (by positivity)) hv
  push_cast at hit
  have tail : (S:ℝ) * (1 * ((1/(q:ℝ))^(2*(2*2^h)+1)/(2*↑(2*2^h:ℕ)+1))) ≤ 1 := by
    rw [one_mul, one_div, inv_pow, ← one_div, ← mul_div_assoc, ← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (q:ℝ)^(4*2^h) := by exact_mod_cast size
      _ ≤ (q:ℝ)^(2*(2*2^h)+1) := pow_le_pow_right₀ q1.le (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*2^h)])
  have ns : (0:ℝ) ≤ S := Nat.cast_nonneg _
  constructor
  · exact hit.1.trans (mul_le_mul_of_nonneg_left bound.1 ns)
  · have upper := mul_le_mul_of_nonneg_left bound.2 ns
    rw [mul_add] at upper
    linarith only [tail, upper, hit.2]

end

theorem machin (D S A B P : ℕ)
    (scale : S = 10^(D+10))
    (f : (A:ℝ) ≤ S*arctan (1/(5:ℝ)) ∧ S*arctan (1/(5:ℝ)) ≤ A+2)
    (g : (B:ℝ) ≤ S*arctan (1/(239:ℝ)) ∧ S*arctan (1/(239:ℝ)) ≤ B+2)
    (hl : 10^10*P + 4*(B+2) ≤ 16*A)
    (hu : 16*(A+2) ≤ 10^10*(P+1) + 4*B) :
    (P:ℝ) ≤ π * 10^D ∧ π * 10^D ≤ ((P+1:ℕ):ℝ) := by
  have hm : (S:ℝ)*π = 16*((S:ℝ)*arctan (1/5))-4*((S:ℝ)*arctan (1/239)) := by
    simp only [one_div]
    linear_combination -4*(S:ℝ)*Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have l : (10:ℝ)^10*P + 4*(B+2) ≤ 16*A := by exact_mod_cast hl
  have u : 16*((A:ℝ)+2) ≤ 10^10*(P+1) + 4*B := by exact_mod_cast hu
  have hscale : (S:ℝ) = 10^D*10^10 := by rw [scale, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have low : (10:ℝ)^10*P ≤ S*π := by linarith only [l, hm, f.1, g.2]
  have high : (S:ℝ)*π ≤ 10^10*((P:ℝ)+1) := by linarith only [u, hm, f.2, g.1]
  rw [hscale] at low high
  push_cast
  constructor <;> linarith only [low,high]
end CollisionBound

namespace UpperBlock

/-- A positive first coordinate forces the single interior case.
For y ≥ 2 the error bound already fails using n ≥ b+d.
For y = 1 use x*(r-x) ≥ r-1 on the interior integer points. -/
private theorem nonzero_coordinates {b d r n x y : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hn : n = x*b+y*d) (hhi : n < d+r*b)
    (bound : 3*n*(r*y-x) < 2*(d+r*b)) : r = 2 ∧ x = 1 ∧ y = 1 := by
  have hxr : x < r := by
    by_contra! h
    linarith only [hn, hhi, mul_le_mul_of_nonneg_right h hb.le,
      mul_le_mul_of_nonneg_right hy hd.le]
  have hy1 : y = 1 := by
    by_contra h
    have hgap : r ≤ r*y-x := by
      linarith only [hxr, mul_le_mul_of_nonneg_left (show 2 ≤ y by omega) hr.le]
    have hbase : b+d ≤ n := by
      linarith only [hn, mul_le_mul_of_nonneg_right hx hb.le,
        mul_le_mul_of_nonneg_right hy hd.le]
    have hprod := mul_le_mul hbase hgap hr.le (show 0 ≤ n by omega)
    linarith only [bound, hprod, hd, mul_pos hr hb,
      mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hd.le]
  subst y
  have hr2 : r ≤ 2 := by
    by_contra! h
    have hprod : r-1 ≤ x*(r-x) := by
      linarith only [mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ r-x-1 by omega)]
    rw [hn] at bound
    linarith only [bound, hd, mul_le_mul_of_nonneg_right hprod hb.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ r-x by omega) hd.le,
      mul_le_mul_of_nonneg_right (show 3 ≤ r by omega) hb.le]
  omega

/-- Use the two determinant coordinates x = c*n-d*q and y = b*q-a*n. -/
theorem classify {α : ℝ} {a b c d r n q : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (det : b*c-a*d=1)
    (low : (a:ℝ) < α*b) (up : ((c+r*a:ℤ):ℝ) > α*((d+r*b:ℤ):ℝ))
    (hlo : d ≤ n) (hhi : n < d+r*b)
    (pos : 0 < (q:ℝ)-α*n) (tiny : 3*(n:ℝ)*(q-α*n) < 2) :
    (∃ t : ℤ, 0 < t ∧ n=t*d ∧ q=t*c) ∨ (r=2 ∧ n=d+b ∧ q=c+a) := by
  let x := c*n-d*q
  let y := b*q-a*n
  have hn : n = x*b+y*d := by
    dsimp [x, y]
    linarith only [congrArg (fun z : ℤ => n*z) det]
  have hq : q = x*a+y*c := by
    dsimp [x, y]
    linarith only [congrArg (fun z : ℤ => q*z) det]
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hlo' : (d:ℝ) ≤ n := by exact_mod_cast hlo
  have hn' := hd'.trans_le hlo'
  push_cast at up
  have hc : α*d < (c:ℝ) := by linarith only [up, mul_lt_mul_of_pos_left low hr']
  have hx : 0 ≤ x := by
    have h : (-1:ℝ) < x := by
      dsimp [x]
      push_cast
      linarith only [tiny, mul_lt_mul_of_pos_right hc hn',
        mul_le_mul_of_nonneg_right hlo' pos.le]
    have : -1 < x := by exact_mod_cast h
    omega
  have hy : 0 < y := by
    have h : (0:ℝ) < y := by
      dsimp [y]
      push_cast
      linarith only [mul_lt_mul_of_pos_left pos hb', mul_lt_mul_of_pos_right low hn']
    exact_mod_cast h
  by_cases hx0 : x = 0
  · left
    refine ⟨y, hy, ?_, ?_⟩
    · simpa only [hx0, zero_mul, zero_add] using hn
    · simpa only [hx0, zero_mul, zero_add] using hq
  have hgap : (r:ℝ)*y-x < ((q:ℝ)-α*n)*((d:ℝ)+(r:ℝ)*b) := by
    dsimp [x, y]
    push_cast
    linarith only [mul_lt_mul_of_pos_left up hn']
  have bound : 3*(n:ℝ)*((r:ℝ)*y-x) < 2*((d:ℝ)+(r:ℝ)*b) := by
    linarith only [mul_lt_mul_of_pos_left hgap (by positivity : 0 < 3*(n:ℝ)),
      mul_lt_mul_of_pos_right tiny (by positivity : 0 < (d:ℝ)+(r:ℝ)*b)]
  have hi : 3*n*(r*y-x) < 2*(d+r*b) := by exact_mod_cast bound
  obtain ⟨hr2,hx1,hy1⟩ := nonzero_coordinates hb hd hr (by omega : 1 ≤ x)
    (by omega : 1 ≤ y) hn hhi hi
  rw [hx1, hy1, one_mul, one_mul] at hn hq
  exact Or.inr ⟨hr2, hn.trans (add_comm _ _), hq.trans (add_comm _ _)⟩

end UpperBlock

namespace ReturnPole
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a258022.R1.lean#L16-L40 (via LTS Wiki)
-- Credit: @NOELOO6
private lemma exact_pole (u : ℝ) (htp : 0 < |tan u|) :
    ∃ q : ℤ, |(q:ℝ)*π-2*u| = 2*arctan (1/|tan u|) ∧
      0 ≤ ((q:ℝ)*π-2*u)*(⌊tan u⌋:ℝ) := by
  let j : ℤ := ⌊u/π+1/2⌋
  have hj₁ : (j:ℝ) ≤ u/π+1/2 := Int.floor_le _
  have hj₂ : u/π+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have h₁ : ((j:ℝ)-1/2)*π ≤ u := (le_div_iff₀ pi_pos).mp (by linarith)
  have h₂ : u < ((j:ℝ)+1/2)*π := (div_lt_iff₀ pi_pos).mp (by linarith)
  let y := u-(j:ℝ)*π
  have hty : tan y = tan u := tan_sub_int_mul_pi ..
  have hyl : -(π/2) < y := by
    have hl : -(π/2) ≤ y := by dsimp [y]; linarith
    refine lt_of_le_of_ne hl ?_
    intro he
    rw [← he] at hty
    rw [← hty] at htp
    simp at htp
  have hyu : y < π/2 := by dsimp [y]; linarith
  have hy : arctan (tan u) = y := by rw [← hty]; exact arctan_tan hyl hyu
  rw [one_div, arctan_inv_of_pos htp]
  rcases le_total 0 (tan u) with ht|ht
  · refine ⟨2*j+1, ?_, ?_⟩
    · push_cast
      rw [abs_of_nonneg ht, hy, abs_of_nonneg (by linarith only [h₂])]
      dsimp [y]
      ring
    · push_cast
      exact mul_nonneg (by linarith only [h₂]) (by exact_mod_cast Int.floor_nonneg.mpr ht)
  · refine ⟨2*j-1, ?_, ?_⟩
    · push_cast
      rw [abs_of_nonpos ht, arctan_neg, hy, abs_of_nonpos (by linarith only [h₁])]
      dsimp [y]
      ring
    · push_cast
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h₁]) ((Int.floor_le _).trans ht)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a258022.R1.H1.lean#L19-L74 (via LTS Wiki)
private lemma arctan_bounds {x : ℝ} (hx : 0 < x) :
    x/(1+x^2) ≤ arctan x ∧ arctan x ≤ x := by
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope arctan hx continuous_arctan.continuousOn
    (differentiable_arctan.differentiableOn)
  rw [Real.deriv_arctan] at eq
  simp [arctan_zero] at eq
  have hcx : c^2 ≤ x^2 := by nlinarith [sq_nonneg (x-c),mul_nonneg (sub_nonneg.mpr hc.2.le) (add_nonneg hc.1.le hx.le)]
  rw [← one_div] at eq
  have ec := (div_eq_div_iff (show 1+c^2 ≠ 0 by positivity) hx.ne').mp eq
  have ea : 0 ≤ arctan x := arctan_nonneg.mpr hx.le
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg ea (sub_nonneg.mpr hcx)]
  · nlinarith [mul_nonneg ea (sq_nonneg c)]

private lemma margins {m t : ℝ} (hm : 100 ≤ m) (lo : m-1 < t) (hi : t < m+1) :
    2 < 2*arctan (1/t)*(m+2) ∧ 2*arctan (1/t)*(m-1) < 2 := by
  have pos : 0 < m-1 := by linarith
  have pos₁ : 0 < m+1 := by linarith
  have pos₂ : 0 < m+2 := by linarith
  have tp := pos.trans lo
  have al := (arctan_bounds (one_div_pos.mpr pos₁)).1
  have au := (arctan_bounds (one_div_pos.mpr pos)).2
  have le : 1/(m+2) ≤ (1/(m+1))/(1+(1/(m+1))^2) := by
    have e : 1/(m+1)/(1+(1/(m+1))^2) = (m+1)/((m+1)^2+1) := by field_simp
    rw [e]
    apply (div_le_div_iff₀ pos₂ (by positivity)).mpr
    nlinarith
  have lt := arctan_lt_arctan_iff.mpr (one_div_lt_one_div_of_lt tp hi)
  have ut := arctan_lt_arctan_iff.mpr (one_div_lt_one_div_of_lt pos lo)
  have l := (div_lt_iff₀ pos₂).mp (le.trans_lt (al.trans_lt lt))
  have u := (lt_div_iff₀ pos).mp (ut.trans_le au)
  constructor
  · linarith only [l]
  · linarith only [u]

theorem pole (x : ℤ) (hm : 100 ≤ |⌊tan (x:ℝ)⌋|) :
    ∃ q : ℤ, 2 < |(q:ℝ)*π-2*((|x|:ℤ):ℝ)| * (((|⌊tan (x:ℝ)⌋|:ℤ):ℝ)+2) ∧
      |(q:ℝ)*π-2*((|x|:ℤ):ℝ)| * (((|⌊tan (x:ℝ)⌋|:ℤ):ℝ)-1) < 2 := by
  have hr : (100:ℝ) ≤ |(⌊tan (x:ℝ)⌋:ℝ)| := by exact_mod_cast hm
  have hd : |tan (x:ℝ) - (⌊tan (x:ℝ)⌋:ℝ)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (tan (x:ℝ))]
  have hh := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt hd)
  have ht : |tan (|(x:ℝ)|)| = |tan (x:ℝ)| := by
    rcases le_total 0 (x:ℝ) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, tan_neg, abs_neg]
  have hp : 0 < |tan (|(x:ℝ)|)| := by rw [ht]; linarith [hh.1]
  obtain ⟨q,hq,_⟩ := exact_pole |(x:ℝ)| hp
  refine ⟨q, ?_⟩
  rw [Int.cast_abs, Int.cast_abs, hq, ht]
  exact margins hr (by linarith [hh.1]) (by linarith [hh.2])

theorem signed_pole (x : ℤ) (hm : 10000 ≤ |⌊tan (x:ℝ)⌋|) :
    ∃ q : ℤ, 1.999 < ((q:ℝ)*π-2*x)*((⌊tan (x:ℝ)⌋:ℤ):ℝ) ∧
      ((q:ℝ)*π-2*x)*((⌊tan (x:ℝ)⌋:ℤ):ℝ) < 2.001 := by
  have hr : (10000:ℝ) ≤ |(⌊tan (x:ℝ)⌋:ℝ)| := by exact_mod_cast hm
  have hd : |tan (x:ℝ) - (⌊tan (x:ℝ)⌋:ℝ)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (tan (x:ℝ))]
  have hh := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt hd)
  have hp : 0 < |tan (x:ℝ)| := by linarith only [hr,hh.1]
  obtain ⟨q,hq,hs⟩ := exact_pole (x:ℝ) hp
  have h := margins (t := |tan (x:ℝ)|) (m := |(⌊tan (x:ℝ)⌋:ℝ)|) (by linarith only [hr]) (by linarith only [hh.1]) (by linarith only [hh.2])
  rw [← hq] at h
  have he : |(q:ℝ)*π-2*x| < 0.0003 := by
    have hl := mul_nonneg (abs_nonneg ((q:ℝ)*π-2*x)) (sub_nonneg.mpr hr)
    linarith only [h.2,hl]
  refine ⟨q, ?_⟩
  rw [← abs_of_nonneg hs, abs_mul]
  constructor <;> linarith only [he,h.1,h.2]

private theorem close_to_pole (z : ℤ) (hz : 10000 ≤ |⌊tan (z:ℝ)⌋|) :
    ∃ q : ℤ, -0.01 < (q:ℝ)*π-2*z ∧ (q:ℝ)*π-2*z < 0.01 := by
  obtain ⟨q,lo,hi⟩ := signed_pole z hz
  have large : (10000:ℝ) ≤ |(⌊tan (z:ℝ)⌋:ℝ)| := by exact_mod_cast hz
  have h := abs_lt.mpr ⟨show -2.001 < ((q:ℝ)*π-2*z)*(⌊tan (z:ℝ)⌋:ℝ) by linarith only [lo], hi⟩
  rw [abs_mul] at h
  refine ⟨q, abs_lt.mp ?_⟩
  linarith only [h, mul_le_mul_of_nonneg_left large (abs_nonneg ((q:ℝ)*π-2*z))]

/-- At opposite inputs the floor identity allows a discrepancy of one.
The return from the second input rules out that discrepancy. -/
theorem opposite (x : ℤ) (hx : 10000 ≤ |x|) (eq : ⌊tan (x:ℝ)⌋ = -x)
    (_big : 10000 ≤ |⌊tan ((-x:ℤ):ℝ)⌋|)
    (next : 10000 ≤ |⌊tan ((⌊tan ((-x:ℤ):ℝ)⌋:ℤ):ℝ)⌋|) :
    ⌊tan ((-x:ℤ):ℝ)⌋ = x := by
  let y := ⌊tan ((-x:ℤ):ℝ)⌋
  have h₁ := Int.floor_le (tan (x:ℝ))
  have h₂ := Int.lt_floor_add_one (tan (x:ℝ))
  rw [eq, Int.cast_neg] at h₁ h₂
  have h₃ : (y:ℝ) ≤ tan ((-x:ℤ):ℝ) := Int.floor_le _
  have h₄ : tan ((-x:ℤ):ℝ) < (y:ℝ)+1 := Int.lt_floor_add_one _
  rw [Int.cast_neg, tan_neg] at h₃ h₄
  have upper : y ≤ x := by exact_mod_cast (show (y:ℝ) ≤ x by linarith only [h₁,h₃])
  have lower : x-2 < y := by exact_mod_cast (show (x:ℝ)-2 < y by linarith only [h₂,h₄])
  change y = x
  by_contra hn
  have near : (y:ℝ) = x-1 := by exact_mod_cast (show y = x-1 by omega)
  obtain ⟨q,hq₁,hq₂⟩ := close_to_pole x (by rw [eq,abs_neg]; exact hx)
  obtain ⟨r,hr₁,hr₂⟩ := close_to_pole y next
  rcases le_or_gt q r with h|h
  · have le : (q:ℝ) ≤ r := by exact_mod_cast h
    linarith only [hq₁,hr₂,near,mul_le_mul_of_nonneg_right le pi_pos.le]
  · have le : (1:ℝ) ≤ q-r := by exact_mod_cast (show 1 ≤ q-r by omega)
    linarith only [hq₂,hr₁,near,mul_le_mul_of_nonneg_right le pi_pos.le,pi_gt_three]

end ReturnPole

namespace ReturnPole

/-- Write t*m in one of the three admissible classes modulo d.
The complementary representative can equal d, since t*m is at least d. -/
theorem residue {a b c d t m p : ℤ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (hm : t*d ≤ m) (det : b*c-a*d=1) (near : |(t*c)*m-p*(t*d)| ≤ 1) :
    ∃ w j : ℕ, (w=0 ∨ w=b.toNat%d.toNat ∨ w=d.toNat-b.toNat%d.toNat) ∧ t*m = d*j + w := by
  have hd' : d ≤ m := by
    have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ t) hd.le
    linarith only [hm, this]
  have hv : d ≤ t*m := by
    have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ t) (hd.le.trans hd')
    linarith only [hd', this]
  have finish (w : ℕ) (hw : (w:ℤ) ≤ d) (hdiv : d ∣ t*m-w) :
      ∃ j : ℕ, t*m = d*j+w := by
    obtain ⟨j, hj⟩ := hdiv
    have hj0 : 0 ≤ j := by
      by_contra! h
      have := mul_neg_of_pos_of_neg hd h
      omega
    refine ⟨j.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hj0]
    omega
  let r := b.toNat % d.toNat
  let k := b.toNat / d.toNat
  have hr : r < d.toNat := Nat.mod_lt _ (by omega)
  have hbq : (r:ℤ) + (d.toNat:ℤ)*k = b.toNat := by
    exact_mod_cast (show r + d.toNat*k = b.toNat from Nat.mod_add_div _ _)
  rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hb.le] at hbq
  let E := (t*c)*m-p*(t*d)
  have hdiv : d ∣ t*m-b*E := by
    refine ⟨b*p*t-a*t*m, ?_⟩
    dsimp [E]
    linarith only [congrArg (fun z : ℤ => t*m*z) det]
  obtain ⟨z, hz⟩ := hdiv
  change |E| ≤ 1 at near
  rw [abs_le] at near
  rcases (by omega : E=0 ∨ E=1 ∨ E= -1) with e | e | e
  · rw [e] at hz
    obtain ⟨j,hj⟩ := finish 0 (by omega) ⟨z, by simpa using hz⟩
    exact ⟨0,j,Or.inl rfl,hj⟩
  · rw [e] at hz
    have dvd : d ∣ t*m-r := ⟨z+k, by linarith only [hz,hbq]⟩
    obtain ⟨j,hj⟩ := finish r (by omega) dvd
    exact ⟨r,j,Or.inr (Or.inl rfl),hj⟩
  · rw [e] at hz
    have diff : ((d.toNat-r:ℕ):ℤ) = d-r := by omega
    have dvd : d ∣ t*m-((d.toNat-r:ℕ):ℤ) := by
      refine ⟨z-k-1, ?_⟩
      rw [diff]
      linarith only [hz,hbq]
    obtain ⟨j,hj⟩ := finish (d.toNat-r) (by omega) dvd
    exact ⟨d.toNat-r,j,Or.inr (Or.inr rfl),hj⟩

private theorem close_bound {x y : ℝ} (hx : 100 ≤ x) (h : |y| * (x-1) < 2) :
    |y| * x < 2.021 := by
  linarith only [h, mul_le_mul_of_nonneg_left hx (abs_nonneg y)]

theorem close_pair {n m q p : ℤ} (hn : 100 ≤ n) (hm : n ≤ m)
    (upper : |(q:ℝ)*Real.pi-2*n| * ((m:ℝ)-1) < 2)
    (upper' : |(p:ℝ)*Real.pi-2*m| * ((n:ℝ)-1) < 2) :
    |q*m-p*n| ≤ 1 ∧ |(q:ℝ)*Real.pi-2*n| * m < 3 ∧
      3*(n:ℝ)*|(q:ℝ)-2/Real.pi*n| < 2 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0:ℝ) ≤ n := by linarith only [hn']
  have hm0 := hn0.trans hm'
  have first := close_bound (hn'.trans hm') upper
  have second := close_bound hn' upper'
  refine ⟨?_, by linarith only [first], ?_⟩
  · have eq : ((q*m-p*n:ℤ):ℝ)*Real.pi =
        ((q:ℝ)*Real.pi-2*n)*m - ((p:ℝ)*Real.pi-2*m)*n := by
      push_cast
      ring
    have det : |((q*m-p*n:ℤ):ℝ)| * Real.pi ≤
        |(q:ℝ)*Real.pi-2*n| * m + |(p:ℝ)*Real.pi-2*m| * n := by
      calc
        _ = |((q*m-p*n:ℤ):ℝ)*Real.pi| := by rw [abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ |((q:ℝ)*Real.pi-2*n)*m| + |((p:ℝ)*Real.pi-2*m)*n| := by
          rw [eq]
          exact abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hn0]
    by_contra! h
    have htwo : (2:ℝ) ≤ |((q*m-p*n:ℤ):ℝ)| := by
      exact_mod_cast (show 2 ≤ |q*m-p*n| by omega)
    linarith only [first, second, det, Real.pi_gt_d2,
      mul_le_mul_of_nonneg_right htwo Real.pi_pos.le]
  · have hscale : |(q:ℝ)-2/Real.pi*n| * Real.pi = |(q:ℝ)*Real.pi-2*n| := by
      have e : ((q:ℝ)-2/Real.pi*n)*Real.pi = (q:ℝ)*Real.pi-2*n := by
        have := Real.pi_pos
        field_simp
      rw [← e, abs_mul, abs_of_pos Real.pi_pos]
    have hnarrow := (mul_le_mul_of_nonneg_left hm' (abs_nonneg ((q:ℝ)*Real.pi-2*n))).trans_lt first
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right h Real.pi_pos.le
    rw [mul_assoc, hscale] at hu
    linarith only [hnarrow, hu, Real.pi_gt_d2]

end ReturnPole

namespace ReturnPole

private theorem multiplier_cap {S e d B : ℕ} (hs : 0 < S) (hd : 0 < d) (he : 0 < e)
    (bound : 3*S ≤ (B+1)^2 * d * e) {E : ℝ} (err : (e:ℝ) ≤ E*S)
    {t m : ℤ} (ht : 0 < t) (hm : t*(d:ℤ) ≤ m)
    (small : ((t:ℝ)*E)*m < 3) : t ≤ (B:ℤ) := by
  have hsR : 0 < (S:ℝ) := by exact_mod_cast hs
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have heR : 0 < (e:ℝ) := by exact_mod_cast he
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hmR : (t:ℝ)*d ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := (mul_pos htR hdR).trans_le hmR
  by_contra! h
  have big : (B:ℝ)+1 ≤ t := by exact_mod_cast (show (B:ℤ)+1 ≤ t by omega)
  have hbound : 3*(S:ℝ) ≤ ((B:ℝ)+1)^2*d*e := by exact_mod_cast bound
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) big 2)
    (by positivity : 0 ≤ (d:ℝ)*e)
  have h₂ := mul_le_mul_of_nonneg_right hmR (mul_pos htR heR).le
  have h₃ := mul_le_mul_of_nonneg_left err (mul_pos htR hm0).le
  linarith only [hbound,h₁,h₂,h₃,mul_lt_mul_of_pos_right small hsR]

/-- A bound for the multiplier permits a single cut on the quotient j,
since t*m is congruent to w modulo d. -/
theorem cut {S e f d B w J : ℕ} (hs : 0 < S) (hd : 0 < d) (he : 0 < e)
    (bound : 3*S ≤ (B+1)^2 * d * e)
    (low : (d*J+w + 2*B)*f ≤ 2*S)
    (high : 2*S ≤ (d*(J+1)+w-B)*e)
    {E : ℝ} (err : (e:ℝ) ≤ E*S ∧ E*S ≤ f)
    {t m : ℤ} {j : ℕ} (ht : 0 < t) (hm : t*(d:ℤ) ≤ m)
    (res : t*m = (d:ℤ)*j + w)
    (lo : 2 < ((t:ℝ)*E)*(m+2)) (hi : ((t:ℝ)*E)*(m-1) < 2)
    (small : ((t:ℝ)*E)*m < 3) : False := by
  have hsR : 0 < (S:ℝ) := by exact_mod_cast hs
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have heR : 0 < (e:ℝ) := by exact_mod_cast he
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hmR : (t:ℝ)*d ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := (mul_pos htR hdR).trans_le hmR
  have resR : (t:ℝ)*m = (d:ℝ)*j+w := by exact_mod_cast res
  have cap := multiplier_cap hs hd he bound err.1 ht hm small
  have capR : (t:ℝ) ≤ B := by exact_mod_cast cap
  rcases le_or_gt j J with h | h
  · have hJ : (d:ℝ)*j ≤ d*J := by exact_mod_cast Nat.mul_le_mul_left d h
    have coeff : (t:ℝ)*m + 2*t ≤ (d:ℝ)*J+w+2*B := by
      linarith only [hJ,capR,resR]
    have hlow : ((d:ℝ)*J+w+2*B)*f ≤ 2*S := by exact_mod_cast low
    have h₁ := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg f)
    have h₂ := mul_le_mul_of_nonneg_left err.2 (by positivity : 0 ≤ (t:ℝ)*m+2*t)
    linarith only [hlow,h₁,h₂,mul_lt_mul_of_pos_right lo hsR]
  · have hJ : (d:ℝ)*(J+1) ≤ d*j := by
      exact_mod_cast Nat.mul_le_mul_left d (show J+1 ≤ j from h)
    have hB : B < d*(J+1)+w := by
      by_contra! h'
      rw [Nat.sub_eq_zero_of_le h',zero_mul] at high
      omega
    have coeff : (d:ℝ)*(J+1)+w-B ≤ (t:ℝ)*m-t := by
      linarith only [hJ,capR,resR]
    have nonneg : 0 ≤ (d:ℝ)*(J+1)+w-B :=
      sub_nonneg.mpr (by exact_mod_cast hB.le)
    have hhigh : 2*(S:ℝ) ≤ ((d*(J+1)+w-B:ℕ):ℝ)*e := by
      exact_mod_cast high
    rw [Nat.cast_sub hB.le] at hhigh
    push_cast at hhigh
    have h₁ := mul_le_mul_of_nonneg_right coeff heR.le
    have h₂ := mul_le_mul_of_nonneg_left err.1 (nonneg.trans coeff)
    linarith only [hhigh,h₁,h₂,mul_lt_mul_of_pos_right hi hsR]


/-- Discard the whole family if even the largest eligible denominator is
too small or if the upper window bound already fails at the first one. -/
theorem early {S e d B : ℕ} (hs : 0 < S) (hd : 0 < d) (he : 0 < e)
    (bound : 3*S ≤ (B+1)^2 * d * e) (skip : B*d ≤ 300 ∨ 2*S ≤ (d-1)*e)
    {E : ℝ} (err : (e:ℝ) ≤ E*S) {t m : ℤ}
    (ht : 0 < t) (hm : t*(d:ℤ) ≤ m) (large : 300 < t*(d:ℤ))
    (hi : ((t:ℝ)*E)*(m-1) < 2) (small : ((t:ℝ)*E)*m < 3) : False := by
  rcases skip with h | h
  · have cap := multiplier_cap hs hd he bound err ht hm small
    have low : (B:ℤ)*d ≤ 300 := by exact_mod_cast h
    exact large.not_ge ((mul_le_mul_of_nonneg_right cap (Int.natCast_nonneg d)).trans low)
  · have hsR : 0 < (S:ℝ) := by exact_mod_cast hs
    have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
    have hmR : (t:ℝ)*d ≤ m := by exact_mod_cast hm
    have hdm : (d:ℝ) ≤ m := by
      linarith only [hmR,mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg d)]
    have coeff : (d:ℝ)-1 ≤ (t:ℝ)*(m-1) := by
      linarith only [hdm,mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr (hd1.trans hdm))]
    have hhigh : 2*(S:ℝ) ≤ ((d-1:ℕ):ℝ)*e := by exact_mod_cast h
    rw [Nat.cast_sub (show 1 ≤ d from hd),Nat.cast_one] at hhigh
    have h₁ := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg e)
    have h₂ := mul_le_mul_of_nonneg_left err ((sub_nonneg.mpr hd1).trans coeff)
    linarith only [hhigh,h₁,h₂,mul_lt_mul_of_pos_right hi hsR]

end ReturnPole

namespace ReturnPole
open Real

/-- A residue test for one reduced fraction or an intermediate fraction.
The interval enclosure is common to all scales of this fraction. -/
theorem cell {P S V W b c d B : ℕ} {a : ℤ} {β : ℝ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ π * S ∧ π * S ≤ ((P+1:ℕ):ℝ))
    (hv : (V:ℝ) ≤ β*S ∧ β*S ≤ W)
    (hb : 0 < b) (hd : 0 < d) (det : (b:ℤ)*c-a*d=1)
    (ok :
      let e := c*P-d*W
      let f := c*(P+1)-d*V
      let safe := fun w : ℕ =>
        let J := (2*S-w*e)/(e*d)
        (d*J+w + 2*B)*f ≤ 2*S ∧ 2*S ≤ (d*(J+1)+w-B)*e
      d*W < c*P ∧ 3*S ≤ (B+1)^2*d*e ∧
        ((B*d ≤ 300 ∨ 2*S ≤ (d-1)*e) ∨ (safe 0 ∧ safe (b%d) ∧ safe (d-b%d))))
    {n q m p t : ℤ} (hn : 300 < n) (hm : n ≤ m) (pair : |q*m-p*n| ≤ 1)
    (lo : 2 < ((q:ℝ)*π-β*n)*(m+2)) (hi : ((q:ℝ)*π-β*n)*(m-1) < 2)
    (small : ((q:ℝ)*π-β*n)*m < 3)
    (ht : 0 < t) (en : n=t*d) (eq : q=t*c) : False := by
  obtain ⟨le,bound,cases⟩ := ok
  have he := Nat.sub_pos_of_lt le
  have L : d*V ≤ c*(P+1) := by
    have H : V ≤ W := by exact_mod_cast hv.1.trans hv.2
    exact (Nat.mul_le_mul_left d H).trans (le.le.trans (Nat.mul_le_mul_left c (by omega)))
  have err : ((c*P-d*W:ℕ):ℝ) ≤ ((c:ℝ)*π-β*d)*S ∧
      ((c:ℝ)*π-β*d)*S ≤ ((c*(P+1)-d*V:ℕ):ℝ) := by
    rw [Nat.cast_sub le.le,Nat.cast_sub L]
    simp only [Nat.cast_mul]
    have cc : (0:ℝ) ≤ c := by positivity
    have dd : (0:ℝ) ≤ d := by positivity
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hp.1 cc,mul_le_mul_of_nonneg_left hv.2 dd]
    · linarith only [mul_le_mul_of_nonneg_left hp.2 cc,mul_le_mul_of_nonneg_left hv.1 dd]
  have e : (q:ℝ)*π-β*n = (t:ℝ)*(c*π-β*d) := by rw [en,eq]; push_cast; ring
  rw [e] at lo hi small
  rw [en] at hn hm
  rw [en,eq] at pair
  rcases cases with skip | ⟨zero,forward,back⟩
  · exact early hs hd he bound skip err.1 ht hm hn hi small
  obtain ⟨w,j,hw,res⟩ := residue (by exact_mod_cast hb) (by exact_mod_cast hd) ht hm det pair
  simp only [Int.toNat_natCast] at hw
  rcases hw with rfl|rfl|rfl
  · exact cut hs hd he bound zero.1 zero.2 err ht hm res lo hi small
  · exact cut hs hd he bound forward.1 forward.2 err ht hm res lo hi small
  · exact cut hs hd he bound back.1 back.2 err ht hm res lo hi small

/-- Check the two possible shapes of a first approximation in each block. -/
theorem advance {P S V W a b c d r : ℕ} {β : ℝ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ π * S ∧ π * S ≤ ((P+1:ℕ):ℝ))
    (hv : (V:ℝ) ≤ β*S ∧ β*S ≤ W)
    {n q m : ℤ} (hn : 300 < n) (hm : n ≤ m)
    (lo : 2 < ((q:ℝ)*π-β*n)*(m+2))
    (tiny : 3*(n:ℝ)*(q-β/π*n)<2)
    (check : ℕ → ℕ → ℕ → Bool)
    (exclude : ∀ {i : ℤ} {j k l : ℕ}, 0 < j → 0 < l → (j:ℤ)*k-i*l=1 →
      check k l j = true → ∀ {t : ℤ}, 0 < t → n=t*l → q=t*k → False)
    (ok : 0 < b ∧ 0 < d ∧ 0 < r ∧ b*c = a*d+1 ∧ a*(P+1) < b*V ∧
      (d+r*b)*W < (c+r*a)*P ∧ check c d b = true ∧
      (r = 2 → check (c+a) (d+b) b = true))
    (start : (d:ℤ) ≤ n) : ((d+r*b:ℕ):ℤ) ≤ n := by
  obtain ⟨hb,hd,hr,det,left,right,first,second⟩ := ok
  have sp : (0:ℝ) < S := by exact_mod_cast hs
  have L : ((a:ℤ):ℝ) < β/π*((b:ℤ):ℝ) := by
    have H : (a:ℝ)*((P+1:ℕ):ℝ) < b*(V:ℝ) := by exact_mod_cast left
    push_cast
    rw [div_mul_eq_mul_div,lt_div_iff₀ pi_pos]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [H,mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_left hv.1 (Nat.cast_nonneg (α:=ℝ) b)]
  have U : (((c:ℤ)+r*a:ℤ):ℝ) > β/π*(((d:ℤ)+r*b:ℤ):ℝ) := by
    have H : ((d:ℝ)+r*b)*W < ((c:ℝ)+r*a)*P := by exact_mod_cast right
    push_cast
    rw [gt_iff_lt,div_mul_eq_mul_div,div_lt_iff₀ pi_pos]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [H,mul_le_mul_of_nonneg_left hp.1 (by positivity : 0 ≤ (c:ℝ)+r*a),
      mul_le_mul_of_nonneg_left hv.2 (by positivity : 0 ≤ (d:ℝ)+r*b)]
  have determinant : (b:ℤ)*c-a*d=1 := sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast det)
  have pos : 0 < (q:ℝ)-β/π*n := by
    have mp : 0 < (m:ℝ)+2 := by
      have : (300:ℝ) < m := by exact_mod_cast hn.trans_le hm
      linarith
    have p := pos_of_mul_pos_left (lt_trans (by norm_num : (0:ℝ)<2) lo) mp.le
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    exact sub_pos.mp p
  by_contra! h
  push_cast at h
  rcases UpperBlock.classify (by exact_mod_cast hb) (by exact_mod_cast hd) (by exact_mod_cast hr)
    determinant L U start h pos tiny with ⟨y,hy,en,eq⟩ | ⟨hr2,en,eq⟩
  · exact exclude hb hd determinant first hy en eq
  · have det' : (b:ℤ)*((c+a:ℕ):ℤ)-a*((d+b:ℕ):ℤ)=1 := by
      push_cast
      linarith only [determinant]
    exact exclude hb (by omega) det' (second (by exact_mod_cast hr2))
      (show (0:ℤ)<1 by decide) (by simpa using en) (by simpa using eq)

private theorem propagate (n : ℤ)
    (step : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
    (scan : ℕ → (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
    (zero : ∀ w, scan 0 w = step w)
    (next : ∀ k w, scan (k+1) w =
        let l := scan k w
        let r := scan k l.1
        (r.1,l.2 && r.2))
    (valid : ∀ w, (step w).2 = true → (w.2.2.2:ℤ) ≤ n → ((step w).1.2.2.2:ℤ) ≤ n)
    (k : ℕ) (w : ℕ × ℕ × ℕ × ℕ) (ok : (scan k w).2 = true) (hle : (w.2.2.2:ℤ) ≤ n) :
    ((scan k w).1.2.2.2:ℤ) ≤ n := by
  induction k generalizing w with
  | zero => rw [zero] at ok ⊢; exact valid w ok hle
  | succ k ih =>
    rw [next] at ok ⊢
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ h₂ (ih w h₁ hle)

open CollisionBound

/- Each side of the pole has a separate continued fraction scan.
For the negative side use 1−2/π, changing (q,p) to (n−q,m−p). -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
theorem finite_gap {n q m p : ℤ} (hn : 300 < n) (hm : n ≤ m) (pair : |q*m-p*n| ≤ 1)
    (lo : 2 < |(q:ℝ)*π-2*n| * (m+2)) (hi : |(q:ℝ)*π-2*n| * (m-1) < 2)
    (small : |(q:ℝ)*π-2*n| * m < 3) (tiny : 3*(n:ℝ)*|(q:ℝ)-2/π*n| < 2) :
    10^4223 < n := by
  let tree (q h d : ℕ) : ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun u => (q^2*(u+2)-u, u*(u+2)))
      (fun i f u =>
        let l := f u
        let r := f (u+4*2^i)
        (l.1*r.2*q^(4*2^i)+r.1*l.2,l.2*r.2)) h d
  let M : ℕ := 10^(8750+10)
  let x := tree 5 12 1
  let y := tree 239 10 1
  let A := M*(5*x.1)/(x.2*5^(4*2^12))
  let B := M*(239*y.1)/(y.2*239^(4*2^10))
  let P := (16*A-4*B)/10^10
  let S : ℕ := 10^8750
  let check (V W c d b : ℕ) :=
    let e := c*P-d*W
    let f := c*(P+1)-d*V
    let B := Nat.sqrt (3*S/(d*e))
    let safe := fun w : ℕ =>
      let J := (2*S-w*e)/(e*d)
      (d*J+w + 2*B)*f ≤ 2*S ∧ 2*S ≤ (d*(J+1)+w-B)*e
    decide (d*W < c*P ∧ 3*S ≤ (B+1)^2*d*e ∧
        ((B*d ≤ 300 ∨ 2*S ≤ (d-1)*e) ∨ (safe 0 ∧ safe (b%d) ∧ safe (d-b%d))))
  let step (V W : ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
    let a := w.1
    let b := w.2.1
    let c := w.2.2.1
    let d := w.2.2.2
    let e := c*P-d*W
    let f := b*W-a*P
    let r := e/f
    let s := f/(e%f)
    let C := c+r*a
    let D := d+r*b
    let ok := decide (
      0 < b ∧ 0 < d ∧ 0 < r ∧ b*c = a*d+1 ∧ a*(P+1) < b*V ∧
      D*W < C*P ∧ check V W c d b = true ∧
      (r = 2 → check V W (c+a) (d+b) b = true))
    ((a+s*C,b+s*D,C,D),ok)
  let scan (V W k : ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
      (step V W) (fun _ f w =>
        let l := f w
        let r := f l.1
        (r.1,l.2 && r.2)) k
  let left : ℕ × ℕ × ℕ × ℕ := (7,11,2,3)
  let right : ℕ × ℕ × ℕ × ℕ := (125,344,4,11)
  let L := P-2*S
  let U := P+1-2*S
  have checked :
      M ≤ 5^(4*2^12) ∧ M ≤ 239^(4*2^10) ∧
      10^10*P + 4*(B+2) ≤ 16*A ∧ 16*(A+2) ≤ 10^10*(P+1) + 4*B ∧ 2*S ≤ P ∧
      (scan (2*S) (2*S) 12 left).2 = true ∧ 10^4223 < (scan (2*S) (2*S) 12 left).1.2.2.2 ∧
      (scan L U 12 right).2 = true ∧ 10^4223 < (scan L U 12 right).1.2.2.2 := by
    clear * -
    decide +kernel +revert
  obtain ⟨sizeA,sizeB,low,high,two,passedA,largeA,passedB,largeB⟩ := checked
  have bound := atan_cell tree (by intros; rfl) (by intros; rfl)
  have f := bound 5 12 M A (by decide) sizeA rfl
  have g := bound 239 10 M B (by decide) sizeB rfl
  have hp : (P:ℝ) ≤ π * S ∧ π * S ≤ ((P+1:ℕ):ℝ) := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using machin 8750 M A B P rfl f g low high
  have hs : 0 < S := by unfold S; positivity
  have finish (V W : ℕ) {β : ℝ} (hv : (V:ℝ) ≤ β*S ∧ β*S ≤ W)
      (w : ℕ × ℕ × ℕ × ℕ) (init : (w.2.2.2:ℤ) ≤ n)
      (passed : (scan V W 12 w).2 = true)
      (large : 10^4223 < (scan V W 12 w).1.2.2.2)
      (q p : ℤ) (pair : |q*m-p*n| ≤ 1) (lo : 2 < ((q:ℝ)*π-β*n)*(m+2))
      (hi : ((q:ℝ)*π-β*n)*(m-1) < 2)
      (small : ((q:ℝ)*π-β*n)*m < 3) (tiny : 3*(n:ℝ)*(q-β/π*n)<2) :
      10^4223 < n := by
    have exclude : ∀ {i : ℤ} {j k l : ℕ}, 0 < j → 0 < l → (j:ℤ)*k-i*l=1 →
        check V W k l j = true → ∀ {t : ℤ}, 0 < t → n=t*l → q=t*k → False := by
      intro i j k l hj hl det checked' t ht en eq
      exact cell (B:=Nat.sqrt (3*S/(l*(k*P-l*W)))) hs hp hv hj hl det
        (of_decide_eq_true checked') hn hm pair lo hi small ht en eq
    have valid : ∀ z, (step V W z).2 = true → (z.2.2.2:ℤ) ≤ n → ((step V W z).1.2.2.2:ℤ) ≤ n := by
      rintro ⟨a,b,c,d⟩ pass hle
      let r := (c*P-d*W)/(b*W-a*P)
      exact advance (a:=a) (b:=b) (c:=c) (d:=d) (r:=r) hs hp hv hn hm lo tiny
        (check V W) exclude (of_decide_eq_true pass) hle
    have endpt := propagate n (step V W) (scan V W) (by intros; rfl) (by intros; rfl)
      valid 12 w passed init
    exact lt_of_lt_of_le (by exact_mod_cast large) endpt
  rcases le_total 0 ((q:ℝ)*π-2*n) with h | h
  · rw [abs_of_nonneg h] at lo hi small
    have hv : ((2*S:ℕ):ℝ) ≤ 2*S ∧ (2:ℝ)*S ≤ ((2*S:ℕ):ℝ) := by norm_num
    apply finish _ _ hv left (by change 3 ≤ n; omega) passedA largeA q p pair lo hi small
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) (by
      have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity)) tiny
  · rw [abs_of_nonpos h] at lo hi small
    have hv : (L:ℝ) ≤ (π-2)*S ∧ (π-2)*S ≤ U := by
      dsimp only [L,U]
      rw [Nat.cast_sub two, Nat.cast_sub (show 2*S ≤ P+1 by omega)]
      push_cast at hp ⊢
      constructor <;> linarith only [hp.1,hp.2]
    have eq : ((n-q:ℤ):ℝ)*π-(π-2)*n = -((q:ℝ)*π-2*n) := by push_cast; ring
    have eq' : ((n-q:ℤ):ℝ)-(π-2)/π*n = -((q:ℝ)-2/π*n) := by push_cast; field_simp; ring
    apply finish _ _ hv right (by change 11 ≤ n; omega) passedB largeB (n-q) (m-p)
    · rw [show (n-q)*m-(m-p)*n= -(q*m-p*n) by ring,abs_neg]
      exact pair
    · rwa [eq]
    · rwa [eq]
    · rwa [eq]
    · rw [eq']
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs _) (by
        have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        positivity)) tiny

end ReturnPole

namespace ReturnPole
open Real

/-- Two integer sites less than four apart cannot both be this close to poles. -/
theorem neighbor {n u q r : ℤ} (hn : 300 < n) (hu : n ≤ u) (small : u < n+4)
    (l : |(q:ℝ)*π-2*n| * ((n:ℝ)-1) < 2)
    (h : |(r:ℝ)*π-2*u| * ((n:ℝ)-1) < 2) : u = n := by
  have hnR : (300:ℝ) < n := by exact_mod_cast hn
  have close {z : ℝ} (hz : |z| * ((n:ℝ)-1) < 2) : -0.01 < z ∧ z < 0.01 := by
    apply abs_lt.mp
    linarith only [hz,mul_le_mul_of_nonneg_left
      (show 200 ≤ (n:ℝ)-1 by linarith only [hnR]) (abs_nonneg z)]
  obtain ⟨hl₁,hl₂⟩ := close l
  obtain ⟨hh₁,hh₂⟩ := close h
  by_contra ne
  have one : 1 ≤ (u:ℝ)-n := by exact_mod_cast (show 1 ≤ u-n by omega)
  have three : (u:ℝ)-n ≤ 3 := by exact_mod_cast (show u-n ≤ 3 by omega)
  have pos : q < r := by
    by_contra! hq
    have le : (r:ℝ) ≤ q := by exact_mod_cast hq
    linarith only [one,hl₂,hh₁,mul_le_mul_of_nonneg_right le pi_pos.le]
  have bound : r-q < 2 := by
    by_contra! hq
    have le : (2:ℝ) ≤ r-q := by exact_mod_cast hq
    linarith only [three,hl₁,hh₂,pi_gt_d2,mul_le_mul_of_nonneg_right le pi_pos.le]
  have eq : (r:ℝ)-q = 1 := by exact_mod_cast (show r-q=1 by omega)
  have step := congrArg (fun x : ℝ => x*π) eq
  rcases le_or_gt (u-n) 1 with h₁ | h₂
  · have le : (u:ℝ)-n ≤ 1 := by exact_mod_cast h₁
    linarith only [le,hl₁,hh₂,pi_gt_d2,step]
  · have ge : 2 ≤ (u:ℝ)-n := by exact_mod_cast (show 2 ≤ u-n by omega)
    linarith only [ge,hl₂,hh₁,pi_lt_d2,step]

end ReturnPole

namespace ReturnPole
open Real

private theorem opposite_signs {x y : ℝ} (hx : |x| < π) (hy : |y| < π)
    (h : |x-y| = π) : |x| + |y| = π := by
  rw [abs_lt] at hx hy
  rcases (abs_eq pi_pos.le).mp h with e | e
  · rw [abs_of_pos (show 0 < x by linarith), abs_of_neg (show y < 0 by linarith)]
    linarith
  · rw [abs_of_neg (show x < 0 by linarith), abs_of_pos (show 0 < y by linarith)]
    linarith

/-- At a zero determinant the return is less than three above n.
Otherwise the two scaled absolute errors sum to π. -/
theorem shape_sharp {n m u a b : ℝ} (hn : 300 < n) (hm : n ≤ m) (hu : n ≤ u)
    (lo : 2 < |a| * (m+2)) (hi : |a| * (m-1) < 2)
    (lo' : 2 < |b| * (u+2)) (hi' : |b| * (u-1) < 2)
    (det : |m*a-n*b| = 0 ∨ |m*a-n*b| = π) :
    u < n+3 ∨ |(π-2)*u-2*n| < 10 := by
  have hn0 : 0 < n := by linarith only [hn]
  have hm0 := hn0.trans_le hm
  have hu0 := hn0.trans_le hu
  have ma : |m*a| = m * |a| := by rw [abs_mul, abs_of_pos hm0]
  have nb : |n*b| = n * |b| := by rw [abs_mul, abs_of_pos hn0]
  have hna := mul_le_mul_of_nonneg_right hm (abs_nonneg a)
  rcases det with zero | unit
  · left
    have eq : m * |a| = n * |b| := by
      rw [← ma, ← nb, sub_eq_zero.mp (abs_eq_zero.mp zero)]
    have hab : |a| ≤ |b| := by
      by_contra! h
      linarith only [eq, hna, mul_lt_mul_of_pos_left h hn0]
    by_contra! bad
    linarith only [lo, hi', eq, hab, mul_le_mul_of_nonneg_right bad (abs_nonneg b)]
  · right
    have ha := mul_le_mul_of_nonneg_right (hn.le.trans hm) (abs_nonneg a)
    have hb := mul_le_mul_of_nonneg_right (hn.le.trans hu) (abs_nonneg b)
    have maLo : 1.98 < m * |a| := by linarith only [ha, lo]
    have maHi : m * |a| < 2.01 := by linarith only [ha, hi]
    have ubHi : u * |b| < 2.01 := by linarith only [hb, hi']
    have total : m * |a| + n * |b| = π := by
      rw [← ma, ← nb]
      exact opposite_signs (by linarith only [ma, maHi, pi_gt_three])
        (by linarith only [nb, ubHi, mul_le_mul_of_nonneg_right hu (abs_nonneg b), pi_gt_three]) unit
    have nbLo : 1.13 < n * |b| := by linarith only [total, maHi, pi_gt_d2]
    have nbHi : n * |b| < 1.17 := by linarith only [total, maLo, pi_lt_d2]
    have ratio : u ≤ 1.8*n := by
      by_contra! bad
      linarith only [nbLo, ubHi, mul_le_mul_of_nonneg_right bad.le (abs_nonneg b)]
    have uaHi : u * |a| < 3.62 := by
      linarith only [mul_le_mul_of_nonneg_right ratio (abs_nonneg a), hna, maHi]
    have identity := congrArg (fun z : ℝ => u*z) total
    rw [abs_lt]
    constructor
    · linarith only [identity, uaHi, nbHi, mul_lt_mul_of_pos_left lo hu0,
        mul_lt_mul_of_pos_left lo' hn0]
    · linarith only [identity, uaHi, nbHi, mul_lt_mul_of_pos_left hi hu0,
        mul_lt_mul_of_pos_left hi' hn0]


end ReturnPole

open OMA.S_oeis_a258024 Real

theorem poles (x : ℤ) (hm : 100 ≤ |g x|) :
    ∃ q : ℤ, 2 < |(q:ℝ)*π-2*((|x|:ℤ):ℝ)| * (((|g x|:ℤ):ℝ)+2) ∧
      |(q:ℝ)*π-2*((|x|:ℤ):ℝ)| * (((|g x|:ℤ):ℝ)-1) < 2 := ReturnPole.pole x hm

/-- At every absolute value from 301 through the certified limit, the orbit
is strictly closer to zero after one or two steps. -/
theorem descent (x : ℤ) (hx : 300 < |x|) (bound : |x| ≤ 10^4223) :
    |g x| < |x| ∨ |g (g x)| < |x| := by
  by_contra! h
  obtain ⟨q,lo,hi⟩ := poles x (by omega)
  obtain ⟨p,_,hi'⟩ := poles (g x) (by omega)
  have he := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (show ((|x|:ℤ):ℝ) ≤ ((|g (g x)|:ℤ):ℝ) by exact_mod_cast h.2) 1) (abs_nonneg _)) hi'
  obtain ⟨det,small,tiny⟩ := ReturnPole.close_pair (by omega) h.1 hi he
  exact bound.not_gt (ReturnPole.finite_gap hx h.1 det lo hi small tiny)

theorem tail_shape (x : ℤ) (hx : 300 < |x|) (hm : |x| ≤ |g x|)
    (hu : |x| ≤ |g (g x)|) (hv : |x| ≤ |g (g (g x))|) :
    |g (g x)| = |x| ∨ |(π-2)*((|g (g x)|:ℤ):ℝ)-2*((|x|:ℤ):ℝ)| < 10 := by
  obtain ⟨q,l,h⟩ := poles x (by omega)
  obtain ⟨p,l',h'⟩ := poles (g x) (by omega)
  obtain ⟨r,_,h''⟩ := poles (g (g x)) (by omega)
  let n := |x|
  let m := |g x|
  let u := |g (g x)|
  have down {a : ℝ} {w : ℤ} (hle : n ≤ w) (hh : |a| * ((w:ℝ)-1)<2) :
      |a| * ((n:ℝ)-1)<2 := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show (n:ℝ) ≤ w by exact_mod_cast hle) 1) (abs_nonneg _)) hh
  have det : |q*m-p*n| ≤ 1 := (ReturnPole.close_pair (by omega) hm h (down hu h')).1
  have eq : |(m:ℝ)*(q*π-2*n)-n*(p*π-2*m)| = 0 ∨
      |(m:ℝ)*(q*π-2*n)-n*(p*π-2*m)| = π := by
    rw [show (m:ℝ)*(q*π-2*n)-n*(p*π-2*m) = ((q*m-p*n:ℤ):ℝ)*π by push_cast; ring,
      abs_mul,abs_of_pos pi_pos,← Int.cast_abs]
    have nonneg := abs_nonneg (q*m-p*n)
    rcases (by omega : |q*m-p*n| = 0 ∨ |q*m-p*n| = 1) with e | e <;> simp [e]
  rcases ReturnPole.shape_sharp (n:=(n:ℝ)) (m:=(m:ℝ)) (u:=(u:ℝ))
    (by exact_mod_cast hx) (by exact_mod_cast hm) (by exact_mod_cast hu)
    l h l' h' eq with close | band
  · have c : u < n+3 := by exact_mod_cast close
    exact .inl (ReturnPole.neighbor hx hu (by omega) (down hm h) (down hv h''))
  · exact .inr band

namespace SmallTan
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a258024.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @ddanila for the certified table and doubling argument.
-- Credit: Sudharsan Rajendiran for the formalization of A258024.
/- The analytic estimates follow the positive-input certificate. We check
the full signed range, including every negative trajectory, and show that
the eighth iterate is 0 or 1. -/

private theorem inside {l u x y : ℝ} (h : (-1 < l ∧ u < 1) ∨ 1 < l ∨ u < -1)
    (a : l ≤ x) (b : y ≤ u) : (-1 < x ∧ y < 1) ∨ 1 < x ∨ y < -1 := by
  rcases h with ⟨hl,hu⟩|hl|hu
  · exact .inl ⟨hl.trans_le a, b.trans_lt hu⟩
  · exact .inr (.inl (hl.trans_le a))
  · exact .inr (.inr (b.trans_lt hu))

private theorem nonzero {x : ℝ} (h : (-1 < x ∧ x < 1) ∨ 1 < x ∨ x < -1) :
    1 - x^2 ≠ 0 := by
  rcases h with ⟨hx,hy⟩|hx|hy
  · nlinarith
  · nlinarith
  · nlinarith

private theorem dbl_mono {x y : ℝ} (h : (-1 < x ∧ y < 1) ∨ 1 < x ∨ y < -1)
    (hle : x ≤ y) : 2*x/(1-x^2) ≤ 2*y/(1-y^2) := by
  have cmp (hp : 0 ≤ 1 + x*y) : 2*x*(1-y^2) ≤ 2*y*(1-x^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hp]
  rcases h with ⟨hl,hu⟩|hl|hu
  · have hx : 0 < 1-x^2 := by nlinarith
    have hy : 0 < 1-y^2 := by nlinarith
    exact (div_le_div_iff₀ hx hy).mpr (cmp (by nlinarith [sq_nonneg (x+y)]))
  · have hx : 0 < -(1-x^2) := by nlinarith
    have hy : 0 < -(1-y^2) := by nlinarith
    rw [← neg_div_neg_eq (2*x), ← neg_div_neg_eq (2*y)]
    exact (div_le_div_iff₀ hx hy).mpr (by simpa only [neg_mul_neg] using cmp (by nlinarith))
  · have hx : 0 < -(1-x^2) := by nlinarith
    have hy : 0 < -(1-y^2) := by nlinarith
    rw [← neg_div_neg_eq (2*x), ← neg_div_neg_eq (2*y)]
    exact (div_le_div_iff₀ hx hy).mpr (by simpa only [neg_mul_neg] using cmp (by nlinarith))

theorem floor_div_pos (a b : ℤ) (h : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < ((a / b : ℤ) : ℝ) + 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast h
  rw [le_div_iff₀ hb, div_lt_iff₀ hb]
  exact_mod_cast And.intro (Int.ediv_mul_le a h.ne') (Int.lt_ediv_add_one_mul_self a h)

private theorem floor_div (a b : ℤ) (h : b ≠ 0) :
    let f := if 0 < b then a/b else (-a)/(-b)
    (f:ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < (f:ℝ) + 1 := by
  dsimp only
  split
  · exact floor_div_pos _ _ (by assumption)
  · simpa only [Int.cast_neg,neg_div_neg_eq] using floor_div_pos (-a) (-b) (by omega)

private theorem round_spec {Q : ℤ} (hq : 0 < (Q:ℝ)) {r : ℤ → ℤ}
    (hr : ∀ z, r z = if 0 < Q^2-z^2 then 2*z*Q^2 / (Q^2-z^2) else -(2*z*Q^2) / -(Q^2-z^2))
    (z : ℤ) (h : (-1 < (z:ℝ)/Q ∧ (z:ℝ)/Q < 1) ∨ 1 < (z:ℝ)/Q ∨ (z:ℝ)/Q < -1) :
    (r z:ℝ)/Q ≤ 2*((z:ℝ)/Q)/(1-((z:ℝ)/Q)^2) ∧
    2*((z:ℝ)/Q)/(1-((z:ℝ)/Q)^2) ≤ ((r z+1:ℤ):ℝ)/Q := by
  have hn := nonzero h
  have hne : (Q:ℝ)^2 - (z:ℝ)^2 ≠ 0 := by
    intro hz
    apply hn
    rw [div_pow, ← sub_eq_zero.mp hz, div_self (by positivity), sub_self]
  have hz : Q^2-z^2 ≠ 0 := by exact_mod_cast hne
  have hs : (Q:ℝ) * (2*((z:ℝ)/Q)/(1-((z:ℝ)/Q)^2)) = ((2*z*Q^2:ℤ):ℝ) / ((Q^2-z^2:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [le_div_iff₀ hq, div_le_iff₀ hq, Int.cast_add, Int.cast_one]
  rw [mul_comm _ (Q:ℝ), hs, hr]
  exact ⟨(floor_div _ _ hz).1, (floor_div _ _ hz).2.le⟩

/-- Start with a radian argument smaller than 2⁻²³. Taylor bounds
for sine and cosine suffice to control its tangent to within 2⁻⁶⁶. -/
theorem small_tan {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2^23) :
    x - 1/2^66 ≤ Real.tan x ∧ Real.tan x ≤ x + 1/2^66 := by
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg a]; linarith
  have hs := Real.sin_bound hx
  have hc := Real.cos_bound hx
  rw [abs_of_nonneg a, abs_le] at hs hc
  have hp (n : ℕ) : x ^ n ≤ ((1:ℝ)/2^23)^n := pow_le_pow_left₀ a b n
  have hca : 1 - 1/2^46 ≤ Real.cos x := by linarith [hc.1, hp 2, hp 4]
  have hcb : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcp : 0 < Real.cos x := by linarith
  have hsa : x - 1/2^69 ≤ Real.sin x := by linarith [hs.1, hp 3, hp 5]
  have hsb : Real.sin x ≤ x + 1/2^69 := by
    linarith [hs.2, hp 5, pow_nonneg a 3]
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcp, div_le_iff₀ hcp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hcb a]
  · linarith [mul_le_mul_of_nonneg_left hca a]

private theorem starting {n : ℕ} (h : n ≤ 300) :
    ((n * (2:ℤ)^78 - 2^44 : ℤ):ℝ)/((2^110:ℤ):ℝ) ≤ Real.tan (n / 2^32) ∧
    Real.tan (n / 2^32) ≤ ((n * (2:ℤ)^78 + 2^44 : ℤ):ℝ)/((2^110:ℤ):ℝ) := by
  have hn : (n:ℝ) ≤ 300 := by exact_mod_cast h
  have H := small_tan (x := n / 2^32) (by positivity) (by linarith)
  push_cast
  constructor <;> linarith [H.1, H.2]

private theorem bound_next {Q : ℤ} (hq : 0 < (Q:ℝ)) {r : ℤ → ℤ}
    (hr : ∀ z, r z = if 0 < Q^2-z^2 then 2*z*Q^2 / (Q^2-z^2) else -(2*z*Q^2) / -(Q^2-z^2))
    {l u : ℤ} {x : ℝ} (h : (-Q < l ∧ u < Q) ∨ Q < l ∨ u < -Q)
    (a : (l:ℝ)/Q ≤ Real.tan x) (b : Real.tan x ≤ (u:ℝ)/Q) :
    (r l:ℝ)/Q ≤ Real.tan (2*x) ∧ Real.tan (2*x) ≤ ((r u+1:ℤ):ℝ)/Q := by
  have p : (-1 < (l:ℝ)/Q ∧ (u:ℝ)/Q < 1) ∨ 1 < (l:ℝ)/Q ∨ (u:ℝ)/Q < -1 := by
    rcases h with ⟨hl,hu⟩|hl|hu
    · left
      rw [lt_div_iff₀ hq, div_lt_iff₀ hq, neg_one_mul, one_mul]
      exact_mod_cast And.intro hl hu
    · right; left
      rw [lt_div_iff₀ hq, one_mul]
      exact_mod_cast hl
    · right; right
      rw [div_lt_iff₀ hq, neg_one_mul]
      exact_mod_cast hu
  rw [Real.tan_two_mul]
  have lu := a.trans b
  exact ⟨(round_spec hq hr _ (inside p le_rfl lu)).1.trans (dbl_mono (inside p le_rfl b) a),
    (dbl_mono (inside p a le_rfl) b).trans (round_spec hq hr _ (inside p lu le_rfl)).2⟩

private theorem valid_spec {Q : ℤ} (hq : 0 < (Q:ℝ)) {r : ℤ → ℤ}
    (hr : ∀ z, r z = if 0 < Q^2-z^2 then 2*z*Q^2 / (Q^2-z^2) else -(2*z*Q^2) / -(Q^2-z^2))
    {j : ℕ} {x : ℝ} {v l u : ℤ}
    (h : ((fun (f : ℤ → ℤ → Bool) (a b : ℤ) =>
      decide ((-Q < a ∧ b < Q) ∨ Q < a ∨ b < -Q) && f (r a) (r b + 1))^[j]
      (fun a b => decide (v*Q < a ∧ b < (v+1)*Q))) l u = true)
    (a : (l:ℝ)/Q ≤ Real.tan x) (b : Real.tan x ≤ (u:ℝ)/Q) :
    (v:ℝ) < Real.tan (2^j*x) ∧ Real.tan (2^j*x) < v+1 := by
  induction j generalizing l u x with
  | zero =>
    rw [pow_zero, one_mul]
    simp only [Function.iterate_zero_apply, decide_eq_true_eq] at h
    refine ⟨lt_of_lt_of_le ?_ a, lt_of_le_of_lt b ?_⟩
    · rw [lt_div_iff₀ hq]
      exact_mod_cast h.1
    · rw [div_lt_iff₀ hq]
      exact_mod_cast h.2
  | succ j ih =>
    simp only [Function.iterate_succ_apply', Bool.and_eq_true, decide_eq_true_eq] at h
    have H := bound_next hq hr h.1 a b
    rw [pow_succ, mul_assoc]
    exact ih h.2 H.1 H.2

private theorem verify (g : ℤ → ℤ)
    (w : ℤ → ℤ) (hw : ∀ z : ℤ, z.natAbs ≤ 300 → g z = w z)
    (he : ∀ i : Fin 601, let z := (i.val:ℤ)-300
      (w z).natAbs ≤ 300 ∧ (w^[8] z = 0 ∨ w^[8] z = 1))
    (x : ℤ) (hx : |x| ≤ 300) :
    g^[8] x = 0 ∨ g^[8] x = 1 := by
  have h (z : ℤ) (hz : z.natAbs ≤ 300) :
      (w z).natAbs ≤ 300 ∧ (w^[8] z = 0 ∨ w^[8] z = 1) := by
    have e := he ⟨(z+300).toNat, by omega⟩
    dsimp only at e
    rwa [show ((z+300).toNat:ℤ)-300=z by omega] at e
  have hiter (n : ℕ) (z : ℤ) (hz : z.natAbs ≤ 300) : g^[n] z = w^[n] z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hw _ hz]
      exact ih _ (h z hz).1
  have hz : x.natAbs ≤ 300 := by rw [abs_le] at hx; omega
  rw [hiter 8 x hz]
  exact (h x hz).2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ends8 (g : ℤ → ℤ) (hg : ∀ x : ℤ, g x = ⌊tan (x:ℝ)⌋)
    (x : ℤ) (hx : |x| ≤ 300) : g^[8] x = 0 ∨ g^[8] x = 1 := by
  let Q : ℤ := 2^110
  let r (z : ℤ) := if 0 < Q^2-z^2 then 2*z*Q^2 / (Q^2-z^2) else -(2*z*Q^2) / -(Q^2-z^2)
  let step (f : ℤ → ℤ → Bool) (a b : ℤ) :=
    decide ((-Q < a ∧ b < Q) ∨ Q < a ∨ b < -Q) && f (r a) (r b + 1)
  let checks (n : ℕ) (v : ℤ) :=
    (step^[32] (fun a b => decide (v*Q < a ∧ b < (v+1)*Q)))
      (n * (2:ℤ)^78 - 2^44) (n * (2:ℤ)^78 + 2^44)
  let table : List ℤ :=
    [0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -226, -1, 0, 7, -1, 0, 3, -2,
      0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -76, -1, 0, 7, -1,
      0, 3, -2, 0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -46, -1,
      0, 8, -1, 0, 3, -2, 0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -6, -1,
      0, -33, -1, 0, 9, -1, 0, 3, -2, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1,
      0, -6, -1, 0, -26, -1, 0, 9, -1, 0, 4, -2, 0, 2, -2, 0, 1, -2, -1,
      1, -3, -1, 0, -6, -1, 0, -21, -1, 0, 10, -1, 0, 4, -2, 0, 2, -2, 0,
      1, -2, -1, 1, -3, -1, 0, -5, -1, 0, -18, -1, 0, 11, -1, 0, 4, -2, 0,
      2, -2, 0, 1, -2, -1, 1, -3, -1, 0, -5, -1, 0, -16, -1, 0, 13, -1, 0,
      4, -2, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1, -5, -1, 0, -14, -1, 0,
      15, -1, 0, 4, -1, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1, -5, -1, 0,
      -12, -1, 0, 17, -1, 0, 4, -1, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1,
      -5, -1, 0, -11, -1, 0, 20, -1, 0, 5, -1, 0, 2, -2, 0, 1, -2, -1, 1,
      -3, -1, 1, -5, -1, 0, -10, -1, 0, 25, -1, 0, 5, -1, 0, 2, -2, 0, 1,
      -2, -1, 1, -3, -1, 1, -4, -1, 0, -10, -1, 0, 32, -1, 0, 5, -1, 0, 3,
      -2, 0, 2, -2, -1, 1, -3, -1, 1, -4, -1, 0, -9, -1, 0, 45]
  let lookup (i : ℕ) := table.getD i 0
  let walk (z : ℤ) := if 0 ≤ z then lookup z.natAbs else -(lookup z.natAbs) - 1
  have table_ok : ∀ i : Fin 300, checks (i.val+1) (lookup (i.val+1)) = true := by
    decide +kernel
  have run_ok : ∀ i : Fin 601, let z := (i.val:ℤ)-300
      (walk z).natAbs ≤ 300 ∧ (walk^[8] z = 0 ∨ walk^[8] z = 1) := by
    decide +kernel
  have spec (n : ℕ) (hn : n ≤ 300) (v : ℤ) (hv : checks n v = true) :
      g n = v ∧ g (-(n:ℤ)) = -v-1 := by
    have H := starting hn
    have b := valid_spec (Q := Q) (r := r) (j := 32) (v := v)
      (by norm_num [Q]) (fun _ => rfl) hv H.1 H.2
    rw [show (2:ℝ)^32 * (n / 2^32) = n by field_simp] at b
    simp only [hg,Int.cast_natCast,Int.cast_neg,Real.tan_neg,Int.floor_eq_iff,Int.cast_sub,
      Int.cast_one]
    constructor
    · exact ⟨b.1.le, b.2⟩
    · constructor <;> linarith [b.1,b.2]
  refine verify g walk ?_ run_ok x hx
  intro z hz
  by_cases h : z = 0
  · subst z
    have e : walk 0 = 0 := by decide +kernel
    rw [e]
    simp [hg]
  have h₁ : z.natAbs - 1 < 300 := by omega
  have H := table_ok ⟨z.natAbs - 1,h₁⟩
  change checks (z.natAbs - 1 + 1) (lookup (z.natAbs - 1 + 1)) = true at H
  rw [show z.natAbs - 1 + 1 = z.natAbs by omega] at H
  have w := spec _ hz _ H
  unfold walk
  split
  · exact (congrArg g (show z = (z.natAbs:ℤ) by omega)).trans w.1
  · exact (congrArg g (show z = -(z.natAbs:ℤ) by omega)).trans w.2

theorem ends (g : ℤ → ℤ) (hg : ∀ x : ℤ, g x = ⌊tan (x:ℝ)⌋)
    (x : ℤ) (hx : |x| ≤ 300) : ∃ k : ℕ, g^[k] x = 0 ∨ g^[k] x = 1 :=
  ⟨8, ends8 g hg x hx⟩

end SmallTan

namespace ReturnPole
open Real

/-- The determinant times π is trapped strictly between consecutive
multiples of π for either of the two excluded sign patterns. -/
theorem signs {x y z q p : ℤ} (hx : 300 < |x|) (hz : |x| ≤ |z|)
    (h1 : 1.94 < ((q:ℝ)*π-2*x)*y) (h2 : ((q:ℝ)*π-2*x)*y < 2.04)
    (h3 : 1.94 < ((p:ℝ)*π-2*y)*z) (h4 : ((p:ℝ)*π-2*y)*z < 2.04)
    (shape : |z| = |x| ∨ |(π-2)*((|z|:ℤ):ℝ)-2*((|x|:ℤ):ℝ)| < 10) :
    z = x ∨ |(π-2)*(z:ℝ)+2*x| < 10 := by
  let D := q*y-p*x
  have det : (D:ℝ)*π = ((q:ℝ)*π-2*x)*y - ((p:ℝ)*π-2*y)*x := by
    dsimp [D]
    push_cast
    ring
  rcases shape with same | band
  · left
    rcases abs_eq_abs.mp same with he | he
    · exact he
    · rw [he] at h3 h4
      push_cast at h3 h4
      exfalso
      rcases le_or_gt D 1 with h | h
      · have hd : (D:ℝ) ≤ 1 := by exact_mod_cast h
        linarith only [det, h1, h3, mul_le_mul_of_nonneg_right hd pi_pos.le, pi_lt_d2]
      · have hd : (2:ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
        linarith only [det, h2, h4, mul_le_mul_of_nonneg_right hd pi_pos.le, pi_gt_three]
  · right
    rw [Int.cast_abs, Int.cast_abs] at band
    have hx' : (300:ℝ) < |(x:ℝ)| := by exact_mod_cast hx
    have hz' : |(x:ℝ)| ≤ |(z:ℝ)| := by exact_mod_cast hz
    have hz0 : (0:ℝ) < |(z:ℝ)| := by linarith only [hx', hz']
    have ratio : (1.5:ℝ) * |(x:ℝ)| < |(z:ℝ)| := by
      have low := (abs_lt.mp band).1
      linarith only [low, hx', mul_lt_mul_of_pos_right pi_lt_d2 hz0]
    have hpos : 0 < ((p:ℝ)*π-2*y)*z := by linarith only [h3]
    have hneg : ((p:ℝ)*π-2*y)*x < 0 := by
      by_contra! hsame
      have tight : 1.5*(((p:ℝ)*π-2*y)*x) ≤ ((p:ℝ)*π-2*y)*z := by
        have h := mul_le_mul_of_nonneg_left ratio.le (abs_nonneg ((p:ℝ)*π-2*y))
        rw [← abs_of_nonneg hsame, ← abs_of_pos hpos, abs_mul, abs_mul]
        linarith only [h]
      rcases le_or_gt D 0 with h | h
      · have hd : (D:ℝ) ≤ 0 := by exact_mod_cast h
        linarith only [det, h1, h4, tight, mul_nonpos_of_nonpos_of_nonneg hd pi_pos.le]
      · have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
        linarith only [det, h2, hsame, mul_le_mul_of_nonneg_right hd pi_pos.le, pi_gt_three]
    rcases le_or_gt ((p:ℝ)*π-2*y) 0 with h | h
    · have hzn : (z:ℝ) < 0 := by
        by_contra! bad
        exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg h bad)
      have hxp : 0 < (x:ℝ) := by
        by_contra! bad
        exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos h bad)
      rw [abs_of_neg hzn, abs_of_pos hxp,
        show (π-2)*(-(z:ℝ))-2*x = -((π-2)*(z:ℝ)+2*x) by ring, abs_neg] at band
      exact band
    · have hzp : 0 < (z:ℝ) := by
        by_contra! bad
        exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos h.le bad)
      have hxn : (x:ℝ) < 0 := by
        by_contra! bad
        exact hneg.not_ge (mul_nonneg h.le bad)
      rw [abs_of_pos hzp, abs_of_neg hxn, mul_neg, sub_neg_eq_add] at band
      exact band

end ReturnPole

namespace ReturnPole
open Real

theorem branch {Y Z a c : ℝ} {A B : ℤ} (hy : 1 ≤ |Y|) (hz : -1.77 < Z ∧ Z < -1.74)
    (h1 : 1.999 < a*Y) (h2 : a*Y < 2.001) (hc : |c| ≤ 2.001)
    (ac : a*Z-c=π*A) (rel : Z = A*Y-B) :
    (A=1 ∨ A= -1) ∧ (B=0 ∨ B= -1) := by
  have anz : A ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at rel
    have low : 1 < B := by exact_mod_cast (show (1:ℝ) < B by linarith only [hz.2,rel])
    have high : B < 2 := by exact_mod_cast (show (B:ℝ) < 2 by linarith only [hz.1,rel])
    omega
  have ha : |a| ≤ 2.001 := calc
    |a| ≤ |a| * |Y| := le_mul_of_one_le_right (abs_nonneg _) hy
    _ = |a*Y| := (abs_mul _ _).symm
    _ ≤ 2.001 := by rw [abs_of_pos (by linarith only [h1] : 0 < a*Y)]; exact h2.le
  have hZ : |Z| ≤ 1.77 := abs_le.mpr ⟨hz.1.le, by linarith only [hz.2]⟩
  have bound : |A| < 2 := by
    have small : |π*(A:ℝ)| < 6 := calc
      _ = |a*Z-c| := by rw [ac]
      _ ≤ |a*Z|+|c| := abs_sub _ _
      _ ≤ 2.001 * 1.77 + 2.001 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul ha hZ (abs_nonneg _) (by norm_num)) hc
      _ < 6 := by norm_num
    rw [abs_mul, abs_of_pos pi_pos] at small
    have h : |(A:ℝ)| < 2 := by
      by_contra! h
      linarith only [small,pi_gt_d2,mul_le_mul_of_nonneg_left h pi_pos.le]
    exact_mod_cast h
  have choice : A = 1 ∨ A = -1 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp bound
    omega
  have finish {U V : ℝ} (hv : 1 ≤ |V|) (l : 1.999 < U*V) (h : U*V < 2.001)
      (uz : 1.13 < U*Z) (eq : Z = V-B) : B = 0 ∨ B = -1 := by
    have hu : U < -0.63 := by
      by_contra! ge
      linarith only [uz,hz.1,mul_le_mul_of_nonpos_right ge
        (show Z ≤ 0 by linarith only [hz.2])]
    have neg : V < 0 := by
      by_contra! ge
      linarith only [l,mul_nonpos_of_nonpos_of_nonneg
        (show U ≤ 0 by linarith only [hu]) ge]
    rw [abs_of_neg neg] at hv
    have lv : -3.2 < V := by
      by_contra! le
      linarith only [h,le,mul_le_mul_of_nonpos_right hu.le neg.le]
    have low : -2 < B := by exact_mod_cast (show (-2:ℝ) < B by linarith only [eq,hz.2,lv])
    have high : B < 1 := by exact_mod_cast (show (B:ℝ) < 1 by linarith only [eq,hz.1,hv])
    omega
  refine ⟨choice, ?_⟩
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  rcases choice with h | h <;> rw [h] at ac rel <;> norm_num at ac rel
  · exact finish hy h1 h2 (by linarith only [ac,cl,pi_gt_d2]) rel
  · exact finish (U := -a) (V := -Y) (by rwa [abs_neg]) (by simpa using h1)
      (by simpa using h2) (by linarith only [ac,cu,pi_gt_d2]) rel

end ReturnPole

namespace ReturnPole
open Real

/-- The product estimates put the magnitude of W strictly between 1
and 2. At the same time the determinant C must vanish, making W integral. -/
theorem reject {Y Z W a b c d : ℝ} {A C D : ℤ}
    (ha : A=1 ∨ A= -1) (hz : -1.77 < Z ∧ Z < -1.74) (rel : Z = A*Y+1)
    (h1 : 1.999 < a*Y) (h2 : a*Y < 2.001)
    (h3 : 1.999 < b*Z) (h4 : b*Z < 2.001)
    (h5 : 1.999 < c*W) (h6 : c*W < 2.001)
    (hd : |d| ≤ 2.001) (bc : b*Z-c*Y= -π)
    (ad : a*W-d=π*C) (ww : W=C*Y-D) : False := by
  have ha' : |(A:ℝ)| = 1 := by rcases ha with h | h <;> norm_num [h]
  have hy : 2.74 < |Y| ∧ |Y| < 2.77 := by
    have e := congrArg abs (show (A:ℝ)*Y = Z-1 by linarith only [rel])
    rw [abs_mul, ha', one_mul, abs_of_neg (show Z-1 < 0 by linarith only [hz.2])] at e
    constructor <;> linarith only [e, hz.1, hz.2]
  have hcy : 5.13 < |c*Y| ∧ |c*Y| < 5.16 := by
    rw [abs_of_pos (show 0 < c*Y by linarith only [bc, h3, pi_gt_three])]
    constructor <;> linarith only [bc, h3, h4, pi_gt_d2, pi_lt_d2]
  have hcw : 1.999 < |c*W| ∧ |c*W| < 2.001 := by
    rw [abs_of_pos (show 0 < c*W by linarith only [h5])]
    exact ⟨h5, h6⟩
  have identity : |c*W| * |Y| = |W| * |c*Y| := by
    rw [abs_mul, abs_mul]
    ring
  have hwl : 1.03 < |W| := by
    by_contra! h
    linarith only [identity, hy.1, hcy.2,
      mul_le_mul_of_nonneg_right h (abs_nonneg (c*Y)),
      mul_le_mul_of_nonneg_right hcw.1.le (abs_nonneg Y)]
  have hwu : |W| < 1.10 := by
    by_contra! h
    linarith only [identity, hy.2, hcy.1,
      mul_le_mul_of_nonneg_right h (abs_nonneg (c*Y)),
      mul_le_mul_of_nonneg_right hcw.2.le (abs_nonneg Y)]
  have small : |a| < 0.74 := by
    have bound : |a| * |Y| < 2.001 := by
      rw [← abs_mul, abs_of_pos (show 0 < a*Y by linarith only [h1])]
      exact h2
    by_contra! h
    linarith only [bound, hy.1, mul_le_mul_of_nonneg_right h (abs_nonneg Y)]
  have squeeze : |π*(C:ℝ)| < 3 := by
    rw [← ad]
    have h := abs_sub (a*W) d
    rw [abs_mul] at h
    linarith only [h, hd, hwu, mul_le_mul_of_nonneg_right small.le (abs_nonneg W)]
  have zero : C = 0 := by
    by_contra h
    have hpos : 0 < |C| := abs_pos.mpr h
    have hc : (1:ℝ) ≤ |(C:ℝ)| := by exact_mod_cast (show 1 ≤ |C| by omega)
    rw [abs_mul, abs_of_pos pi_pos] at squeeze
    linarith only [squeeze, mul_le_mul_of_nonneg_left hc pi_pos.le, pi_gt_three]
  have e : W = -(D:ℝ) := by simpa [zero] using ww
  rw [e, abs_neg] at hwl hwu
  have dl : 1 < |D| := by exact_mod_cast (show (1:ℝ) < |(D:ℝ)| by linarith only [hwl])
  have du : |D| < 2 := by exact_mod_cast (show |(D:ℝ)| < (2:ℝ) by linarith only [hwu])
  omega

end ReturnPole

namespace ReturnPole
open Real

private theorem ratio_band {x z : ℤ} (hx : 10000 ≤ |x|)
    (h : |(π-2)*(z:ℝ)+2*x| < 10) :
    -1.77 < (z:ℝ)/x ∧ (z:ℝ)/x < -1.74 := by
  have large : (10000:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast hx
  have ax : (0:ℝ) < |(x:ℝ)| := by linarith only [large]
  have nx := abs_pos.mp ax
  have est : |(π-2)*((z:ℝ)/x)+2| < 0.001 := by
    rw [show (π-2)*((z:ℝ)/x)+2 = ((π-2)*z+2*x)/x by field_simp,
      abs_div,div_lt_iff₀ ax]
    linarith only [large,h]
  obtain ⟨hl,hu⟩ := abs_lt.mp est
  have pos : 0 < π-2 := by linarith [pi_gt_three]
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [hl,pi_gt_d2]
  · apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [hu,pi_lt_d4]

private theorem index_one {a b Y Z : ℝ} {D : ℤ}
    (h1 : 1.999 < a*Y) (h2 : a*Y < 2.001)
    (h3 : 1.999 < b*Z) (h4 : b*Z < 2.001)
    (hz : -1.77 < Z ∧ Z < -1.74) (ab : a*Y-b=π*D) : D=1 := by
  have bp : 0 < -b := by
    by_contra! h
    linarith only [h3,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b)
      (by linarith only [hz.2] : Z ≤ 0)]
  have bl : -2 < b := by linarith only [h4,mul_lt_mul_of_pos_left hz.2 bp]
  have dp : (0:ℝ) < D := pos_of_mul_pos_right (by rw [← ab]; linarith) pi_pos.le
  have du : (D:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ pi_pos.le
    linarith only [ab,h2,bl,pi_gt_three]
  have : 0 < D := by exact_mod_cast dp
  have : D < 2 := by exact_mod_cast du
  omega

/-- The four nearest-pole equations cannot all hold on a nonreturning
segment with no drop below the starting magnitude. -/
theorem four_arrows {x y z w v q p r s : ℤ}
    (hx : 10000 ≤ |x|) (hy : |x| ≤ |y|) (hw : |x| ≤ |w|) (hv : |x| ≤ |v|)
    (band : |(π-2)*(z:ℝ)+2*x| < 10)
    (e1 : 1.999 < ((q:ℝ)*π-2*x)*y ∧ ((q:ℝ)*π-2*x)*y < 2.001)
    (e2 : 1.999 < ((p:ℝ)*π-2*y)*z ∧ ((p:ℝ)*π-2*y)*z < 2.001)
    (e3 : 1.999 < ((r:ℝ)*π-2*z)*w ∧ ((r:ℝ)*π-2*z)*w < 2.001)
    (e4 : 1.999 < ((s:ℝ)*π-2*w)*v ∧ ((s:ℝ)*π-2*w)*v < 2.001) :
    z = y ∨ z = -y := by
  let Y : ℝ := y / (x:ℝ)
  let Z : ℝ := z / (x:ℝ)
  let W : ℝ := w / (x:ℝ)
  let a := ((q:ℝ)*π-2*x)*x
  let b := ((p:ℝ)*π-2*y)*x
  let c := ((r:ℝ)*π-2*z)*x
  let d := ((s:ℝ)*π-2*w)*x
  let A := q*z-r*x
  let B := p*z-r*y
  let C := q*w-s*x
  let D := p*w-s*y
  have large : (10000:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast hx
  have ax : (0:ℝ) < |(x:ℝ)| := by linarith
  have nx := abs_pos.mp ax
  have ay : 1.999 < a*Y ∧ a*Y < 2.001 := by
    rwa [show a*Y = ((q:ℝ)*π-2*x)*y by dsimp [a,Y]; field_simp]
  have bz : 1.999 < b*Z ∧ b*Z < 2.001 := by
    rwa [show b*Z = ((p:ℝ)*π-2*y)*z by dsimp [b,Z]; field_simp]
  have cw : 1.999 < c*W ∧ c*W < 2.001 := by
    rwa [show c*W = ((r:ℝ)*π-2*z)*w by dsimp [c,W]; field_simp]
  have bound (u : ℤ) (e : ℝ) (hu : |x| ≤ |u|) (he : 1.999 < e*u ∧ e*u < 2.001) :
      |e*x| ≤ 2.001 := by
    have le : |(x:ℝ)| ≤ |(u:ℝ)| := by exact_mod_cast hu
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left le (abs_nonneg e)
    rw [← abs_mul e (u:ℝ),abs_of_pos (by linarith only [he.1] : 0 < e*u)] at h
    exact h.trans he.2.le
  have yz : 1 ≤ |Y| := by
    rw [show Y = (y:ℝ)/x from rfl,abs_div,le_div_iff₀ ax,one_mul]
    exact_mod_cast hy
  have hz : -1.77 < Z ∧ Z < -1.74 := ratio_band hx band
  have det : q*y-p*x = 1 := by
    apply index_one ay.1 ay.2 bz.1 bz.2 hz
    dsimp [a,Y,b]
    push_cast
    field_simp
    ring
  have ac : a*Z-c=π*A := by dsimp [a,Z,c,A]; push_cast; field_simp; ring
  have rel : Z=A*Y-B := by
    dsimp [Z,Y,A,B]
    have detR : (q:ℝ)*y-p*x=1 := by exact_mod_cast det
    push_cast
    field_simp
    linarith only [congrArg (fun u : ℝ => z*u) detR]
  obtain ⟨ha,hb⟩ := branch yz hz ay.1 ay.2 (bound w _ hw e3) ac rel
  rcases hb with zero | neg
  · rw [zero,Int.cast_zero,sub_zero] at rel
    rcases ha with pos | negA
    · rw [pos,Int.cast_one,one_mul] at rel
      left
      exact_mod_cast (div_left_inj' nx).mp rel
    · rw [negA,Int.cast_neg,Int.cast_one,neg_one_mul] at rel
      right
      have hh : (z:ℝ)/x = -(y:ℝ)/x := by rw [neg_div]; exact rel
      exact_mod_cast (div_left_inj' nx).mp hh
  · have bc : b*Z-c*Y=π*B := by dsimp [b,Z,c,Y,B]; push_cast; field_simp; ring
    rw [neg,Int.cast_neg,Int.cast_one,mul_neg_one] at bc
    rw [neg,Int.cast_neg,Int.cast_one,sub_neg_eq_add] at rel
    have ad : a*W-d=π*C := by dsimp [a,W,d,C]; push_cast; field_simp; ring
    have ww : W=C*Y-D := by
      dsimp [W,Y,C,D]
      have detR : (q:ℝ)*y-p*x=1 := by exact_mod_cast det
      push_cast
      field_simp
      linarith only [congrArg (fun u : ℝ => w*u) detR]
    exact (reject ha hz rel ay.1 ay.2 bz.1 bz.2 cw.1 cw.2 (bound v _ hv e4) bc ad ww).elim
end ReturnPole

/-- The signed finite theorem, including a bound for the number of steps. -/
theorem reaches (x : ℤ) (hx : |x| ≤ 10^4223) :
    ∃ k : ℕ, k ≤ 2*x.natAbs+8 ∧ (g^[k] x = 0 ∨ g^[k] x = 1) := by
  generalize he : x.natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases small : |x| ≤ 300
    · exact ⟨8, by omega, SmallTan.ends8 g (fun _ => rfl) x small⟩
    obtain ⟨j,cap,drop⟩ : ∃ j : ℕ, j ≤ 2 ∧ |g^[j] x| < |x| := by
      rcases descent x (not_le.mp small) hx with one | two
      · exact ⟨1,by decide,one⟩
      · exact ⟨2,by decide,two⟩
    have lt : (g^[j] x).natAbs < n := by
      rw [← he]
      exact_mod_cast (show (((g^[j] x).natAbs:ℤ)) < (x.natAbs:ℤ) by simpa using drop)
    obtain ⟨k,hk,out⟩ := ih _ lt (g^[j] x) (drop.le.trans hx) rfl
    refine ⟨k+j,by omega,?_⟩
    rwa [Function.iterate_add_apply]


theorem fixed01 {x : ℤ} (h : x = 0 ∨ x = 1) : g x = x := by
  rcases h with rfl|rfl
  · simp [g]
  · unfold g
    rw [Int.floor_eq_iff]
    push_cast
    refine ⟨(lt_tan (by norm_num) (by linarith [pi_gt_three])).le, ?_⟩
    have hcos := one_sub_sq_div_two_lt_cos (by norm_num : (1:ℝ) ≠ 0)
    rw [tan_eq_sin_div_cos,div_lt_iff₀ (by linarith)]
    linarith [sin_le_one (1:ℝ)]

theorem above_small {K : ℕ} (size : 4 ≤ K) {n : ℤ} (h : 10^K < n) :
    10000 ≤ n := by
  have powbound : (10:ℤ)^4 ≤ 10^K := pow_le_pow_right₀ (by decide) size
  exact le_trans (show (10000:ℤ)≤10^(4:ℕ) by norm_num) (powbound.trans h.le)

theorem signed (x : ℤ) (hx : 10000 ≤ |g x|) :
    ∃ q : ℤ, 1.999 < ((q:ℝ)*π-2*x)*g x ∧ ((q:ℝ)*π-2*x)*g x < 2.001 :=
  ReturnPole.signed_pole x hx

/-- If none of the next four iterates decreases the starting magnitude,
the point or its image is already on an orbit of period dividing two. -/
theorem local_period (x : ℤ) (hx : 10000 ≤ |x|)
    (h1 : |x| ≤ |g x|) (h2 : |x| ≤ |g (g x)|)
    (h3 : |x| ≤ |g (g (g x))|) (h4 : |x| ≤ |g (g (g (g x)))|) :
    g (g x) = x ∨ g (g (g x)) = g x := by
  obtain ⟨q,qa⟩ := signed x (hx.trans h1)
  obtain ⟨p,pa⟩ := signed (g x) (hx.trans h2)
  obtain ⟨r,ra⟩ := signed (g (g x)) (hx.trans h3)
  obtain ⟨s,sa⟩ := signed (g (g (g x))) (hx.trans h4)
  have shape := tail_shape x (by omega) h1 h2 h3
  rcases ReturnPole.signs (q:=q) (p:=p) (y:=g x) (by omega) h2
      (by linarith only [qa.1]) (by linarith only [qa.2])
      (by linarith only [pa.1]) (by linarith only [pa.2]) shape with fix | band
  · exact .inl fix
  right
  rcases ReturnPole.four_arrows hx h1 h3 h4 band qa pa ra sa with eq|eq
  · rw [eq,eq]
  · rw [eq] at h3 h4 ⊢
    exact ReturnPole.opposite (g x) (hx.trans h1) eq (hx.trans h3) (hx.trans h4)

/-- Uniform termination into a fixed point or a two-cycle, for every
signed starting integer. -/
theorem eventual (x : ℤ) :
    ∃ k : ℕ, k ≤ 4*x.natAbs+8 ∧ g (g (g^[k] x)) = g^[k] x := by
  generalize he : x.natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases small : |x| ≤ 10^4223
    · obtain ⟨k,cap,out⟩ := reaches x small
      have hh := fixed01 out
      exact ⟨k,by omega,by rw [hh,hh]⟩
    have hx := above_small (K:=4223) (by decide) (lt_of_not_ge small)
    by_cases step : ∃ j : ℕ, j ≤ 4 ∧ |g^[j] x| < |x|
    · obtain ⟨j,j4,drop⟩ := step
      have lt : (g^[j] x).natAbs < n := by
        rw [← he]
        exact_mod_cast (show (((g^[j] x).natAbs:ℤ)) < (x.natAbs:ℤ) by simpa using drop)
      obtain ⟨k,hk,out⟩ := ih _ lt (g^[j] x) rfl
      exact ⟨k+j,by omega,by rwa [Function.iterate_add_apply]⟩
    push Not at step
    rcases local_period x hx (step 1 (by decide)) (step 2 (by decide))
      (step 3 (by decide)) (step 4 (by decide)) with f|f
    · exact ⟨0,by omega,f⟩
    · exact ⟨1,by omega,f⟩


/-- The iterate at any later time agrees with the one two steps after it. -/
theorem period_bound (x : ℤ) (k : ℕ) (hk : 4*x.natAbs+8 ≤ k) :
    g^[k+2] x = g^[k] x := by
  obtain ⟨i,hi,h⟩ := eventual x
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (hi.trans hk)
  rw [show i+j+2=j+(2+i) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply g 2 i,show g^[2] (g^[i] x) = g^[i] x from h,
    show i+j=j+i by omega,Function.iterate_add_apply]

theorem at_two {x : ℤ} (two : g (g x) = x) (i : ℕ) :
    g^[i] x = x ∨ g^[i] x = g x := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h,two])

theorem terminal_of_two {x : ℤ} (two : g (g x) = x) {i : ℕ}
    (ends : g^[i] x = 0 ∨ g^[i] x = 1) : x = 0 ∨ x = 1 := by
  rcases at_two two i with h|h
  · rwa [h] at ends
  · rw [h] at ends
    have eq := fixed01 ends
    rw [two] at eq
    exact eq.symm ▸ ends

/- Above the finite range there are two logically separate obstructions.
The first concerns constant orbits and the second genuine two-cycles. -/
def H1 : Prop := ∀ x : ℤ, 10^4223 < |x| → g x ≠ x

def H2 : Prop :=
  ∀ x : ℤ, 10^4223 < |x| → |x| ≤ |g x| → g x ≠ x → g (g x) ≠ x

theorem terminal (h1 : H1) (h2 : H2) {x : ℤ} (two : g (g x) = x)
    (le : |x| ≤ |g x|) : x = 0 ∨ x = 1 := by
  rcases le_or_gt |x| (10^4223) with small|large
  · obtain ⟨_,_,ends⟩ := reaches x small
    exact terminal_of_two two ends
  exact (h2 x large le (h1 x large) two).elim

theorem sufficient (h1 : H1) (h2 : H2) (x : ℤ) : ∃ k : ℕ, g^[k] x = 0 ∨ g^[k] x = 1 := by
  obtain ⟨k,_,two⟩ := eventual x
  rcases le_total |g^[k] x| |g (g^[k] x)| with le | le
  · exact ⟨k,terminal h1 h2 two le⟩
  · refine ⟨k+1,?_⟩
    rw [Function.iterate_succ_apply']
    exact terminal h1 h2 (congrArg g two) (by rw [two]; exact le)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a258021.R1.lean#L23-L60 (via LTS Wiki)
-- Credit: @Air-crypto for the density argument.
open Set
theorem floor_tan_surjective : Function.Surjective (fun n : ℕ => g n) := by
  intro c
  let : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let a : AddCircle Real.pi := ((1 : ℝ) : AddCircle Real.pi)
  have hirr : Irrational (1 / Real.pi) := by
    simp [one_div]
  have hdZ : DenseRange (fun z : ℤ => z • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hdN : DenseRange (fun n : ℕ => n • a) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  let u := Real.arctan (c : ℝ)
  let v := Real.arctan ((c : ℝ) + 1)
  have huv : u < v := Real.arctan_strictMono (by linarith)
  have hopen : IsOpen ((fun x : ℝ => (x : AddCircle Real.pi)) '' Ioo u v) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨n, hmem⟩ := hdN.exists_mem_open hopen ((nonempty_Ioo.mpr huv).image _)
  obtain ⟨x, hx, hxn⟩ := hmem
  have heq : (x : AddCircle Real.pi) = ((n : ℝ) : AddCircle Real.pi) := by
    change (x : AddCircle Real.pi) =
      n • QuotientAddGroup.mk' (AddSubgroup.zmultiples Real.pi) (1 : ℝ) at hxn
    rw [← map_nsmul, nsmul_eq_mul, mul_one] at hxn
    exact hxn
  have hper : x - (n : ℝ) ∈ AddSubgroup.zmultiples Real.pi :=
    QuotientAddGroup.eq_iff_sub_mem.mp heq
  obtain ⟨k, hk⟩ := hper
  have hshift : x = (n : ℝ) + (k : ℝ) * Real.pi := by
    change k • Real.pi = x - (n : ℝ) at hk
    rw [zsmul_eq_mul] at hk
    linarith
  have htan : Real.tan x = Real.tan (n : ℝ) := by
    rw [hshift, Real.tan_add_int_mul_pi]
  have hxdom : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan _).trans hx.1, hx.2.trans (Real.arctan_lt_pi_div_two _)⟩
  have hlo := Real.strictMonoOn_tan (Real.arctan_mem_Ioo (c : ℝ)) hxdom hx.1
  have hhi := Real.strictMonoOn_tan hxdom (Real.arctan_mem_Ioo ((c : ℝ) + 1)) hx.2
  rw [Real.tan_arctan, htan] at hlo
  rw [Real.tan_arctan, htan] at hhi
  refine ⟨n, Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩⟩

theorem necessary
    (valid : ∀ n : ℕ, ∃ k : ℕ, g^[k] (n:ℤ) = 0 ∨ g^[k] (n:ℤ) = 1) : H1 ∧ H2 := by
  have impossible (x : ℤ) (hx : 10^4223 < |x|) (two : g (g x) = x) : False := by
    have large := above_small (K:=4223) (by decide) hx
    obtain ⟨n,hn⟩ := floor_tan_surjective x
    change g (n:ℤ) = x at hn
    obtain ⟨k,hk⟩ := valid n
    have out : g^[k] x = 0 ∨ g^[k] x = 1 := by
      rw [← hn,← Function.iterate_succ_apply,Function.iterate_succ_apply',fixed01 hk]
      exact hk
    rcases terminal_of_two two out with h|h <;> simp [h] at large
  exact ⟨fun x hx eq => impossible x hx (by rw [eq,eq]),fun x hx _ _ => impossible x hx⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258024.main := by
  intro h1 h2 n
  exact sufficient h1 h2 n

end OMA.R_oeis_a258024_R2
