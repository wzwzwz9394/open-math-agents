import FormalConjectures.OEIS.«11545»
import Mathlib

-- Reduction OeisA11545.conjecture2.R3 of $a(n)$ is the integer whose decimal digits are the first $n+1$ decimal digits of $\pi$ — conjecture2
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA11545_conjecture2_R3

/- OEIS A011545, second conjecture, and A332045.
Check exponents 0 through 600000 by sparse decimal intervals, then
reduce to two exact tests for the first possible exceptional exponent. -/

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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA11545.conjecture2.R1.lean#L38-L57 (via LTS Wiki)
-- Credit: @Deldor14 for the coarse width bound.
private theorem atan_polynomial {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    x-x^3/3 ≤ arctan x ∧ arctan x ≤ x-x^3/3+x^5/5 := by
  have h := atan_bounds hx h1 1
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1,h.2]

private theorem width_upper {m c : ℝ} (hm : 1 < m) (hc : 0 < c)
    (bound : c < (3*c-π)*m^2) : π / arctan (1/m) < π*m + c/m := by
  have hm0 : 0 < m := by linarith
  have ha := (atan_polynomial (x:=1/m) (by positivity) (by rw [div_lt_one hm0]; exact hm)).1
  have hpos : 0 < π*m+c/m := by positivity
  apply (div_lt_iff₀ (arctan_pos.mpr (by positivity))).mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha hpos.le)
  field_simp
  nlinarith only [bound]

theorem coarse {m : ℝ} (hm : 10 ≤ m) : π / arctan (1/m) < π*m + 2/m := by
  apply width_upper (by linarith) (by norm_num)
  have hsq : 100 ≤ m^2 := by nlinarith [sq_nonneg (m-10)]
  nlinarith [mul_nonneg (show 0 ≤ 4-π by linarith [pi_lt_four]) (sq_nonneg m)]

theorem certified_digit {P D j : ℕ} (hj : j ≤ D)
    (bounds : (P:ℝ) ≤ π * 10^D ∧ π * 10^D ≤ ((P+1:ℕ):ℝ)) :
    ((P/10^(D-j) : ℕ):ℝ) ≤ π*10^j ∧ π*10^j ≤ ((P/10^(D-j) : ℕ):ℝ)+1 := by
  let z := P/10^(D-j)
  have dp : 0 < (10:ℕ)^(D-j) := by positivity
  have hp : (0:ℝ) < 10^(D-j) := by positivity
  have hl : z * 10^(D-j) ≤ P := Nat.div_mul_le_self P _
  have hu : P+1 ≤ (z+1) * 10^(D-j) :=
    (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have power : π*10^j*10^(D-j) = π*10^D := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [power]
    exact le_trans (by exact_mod_cast hl) bounds.1
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [power]
    exact le_trans bounds.2 (by exact_mod_cast hu)

theorem no_hit {n j z : ℕ} (hn : 1 ≤ n) (left : n < j) (right : j < 2*n)
    (digit : z % 10 ≠ 9) (bounds : (z:ℝ) ≤ π*10^j ∧ π*10^j ≤ z+1) :
    ¬ ∃ k : ℤ, π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n) := by
  rintro ⟨k,lo,hi⟩
  have large : (10:ℝ) ≤ 10^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hn
  have upper := hi.trans (coarse large)
  have shift : π*10^n * 10^(j-n) = π*10^j := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le left.le]
  have slide : 2 / (10:ℝ)^n * 10^(j-n) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    calc
      _ < (10:ℝ)^(j-n+1) := by rw [pow_succ']; gcongr; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have a : (z:ℝ) < k*10^(j-n) := by
    apply lt_of_le_of_lt bounds.1
    rw [← shift]
    exact mul_lt_mul_of_pos_right lo (by positivity)
  have b : (k:ℝ)*10^(j-n) < (z:ℝ)+2 := by
    have hh := mul_lt_mul_of_pos_right upper (show 0 < (10:ℝ)^(j-n) by positivity)
    rw [add_mul, shift] at hh
    linarith only [hh, bounds.2, slide]
  have aa : (z:ℤ) < k*10^(j-n) := by exact_mod_cast a
  have bb : k*10^(j-n) < (z:ℤ)+2 := by exact_mod_cast b
  have dv : (10:ℤ) ∣ k*10^(j-n) :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j-n ≠ 0)) _
  omega

theorem direct {n : ℕ} (small : n < 2) :
    ¬ ∃ k : ℤ, π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n) := by
  rintro ⟨k,lo,hi⟩
  interval_cases n
  · rw [pow_zero, div_one, arctan_one] at hi
    have a : (3:ℤ) < k := by exact_mod_cast (show (3:ℝ) < k by simpa using pi_gt_three.trans (by simpa using lo : π < (k:ℝ)))
    have b : k < (4:ℤ) := by
      have hh : π / (π/4) = (4:ℝ) := by field_simp
      rw [hh] at hi
      exact_mod_cast hi
    omega
  · rw [pow_one] at lo hi
    have a : (31:ℤ) < k := by exact_mod_cast (show (31:ℝ) < k by linarith [Real.pi_gt_d20])
    have b : k < (32:ℤ) := by
      have hit := hi.trans (coarse (by norm_num : (10:ℝ) ≤ 10))
      exact_mod_cast (show (k:ℝ) < 32 by linarith [Real.pi_lt_d20])
    omega

/- Any non-nine digit in positions n+1 through 2n−1 rules out a hit.
One rational enclosure of π supplies the full list of digit tests. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
theorem finite_collision {n : ℕ} (hn : n ≤ 600000) :
    ¬ ∃ k : ℤ, π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n) := by
  by_cases small : n < 2
  · exact direct small
  let tree (q h d : ℕ) : ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun u => (q^2*(u+2)-u, u*(u+2)))
      (fun i f u =>
        let l := f u
        let r := f (u+4*2^i)
        (l.1*r.2*q^(4*2^i)+r.1*l.2,l.2*r.2)) h d
  let S : ℕ := 10^(600023+10)
  let x := tree 5 18 1
  let y := tree 239 16 1
  let A := S*(5*x.1)/(x.2*5^(4*2^18))
  let B := S*(239*y.1)/(y.2*239^(4*2^16))
  let P := (16*A-4*B)/10^10
  let js : List ℕ := [3, 4, 6, 11, 20, 39, 75, 148, 295, 587, 1173, 2345, 4689, 9377, 18752, 37502, 75001, 150001, 300001, 600001]
  have checked :
      S ≤ 5^(4*2^18) ∧ S ≤ 239^(4*2^16) ∧
      10^10*P + 4*(B+2) ≤ 16*A ∧ 16*(A+2) ≤ 10^10*(P+1) + 4*B ∧
      js.all (fun j => decide (j ≤ 600023 ∧ (P/10^(600023-j))%10 ≠ 9)) = true := by
    clear * -
    decide +kernel +revert
  obtain ⟨sizeA,sizeB,low,high,digit⟩ := checked
  have bracket := atan_cell tree (by intros; rfl) (by intros; rfl)
  have f := bracket 5 18 S A (by decide) sizeA rfl
  have g := bracket 239 16 S B (by decide) sizeB rfl
  have bounds := machin 600023 S A B P rfl f g low high
  have cover : ∃ j ∈ js, n < j ∧ j < 2*n := by
    by_cases h3 : n < 3
    · exact ⟨3, by dsimp only [js]; decide, h3, by omega⟩
    by_cases h4 : n < 4
    · exact ⟨4, by dsimp only [js]; decide, h4, by omega⟩
    by_cases h6 : n < 6
    · exact ⟨6, by dsimp only [js]; decide, h6, by omega⟩
    by_cases h11 : n < 11
    · exact ⟨11, by dsimp only [js]; decide, h11, by omega⟩
    by_cases h20 : n < 20
    · exact ⟨20, by dsimp only [js]; decide, h20, by omega⟩
    by_cases h39 : n < 39
    · exact ⟨39, by dsimp only [js]; decide, h39, by omega⟩
    by_cases h75 : n < 75
    · exact ⟨75, by dsimp only [js]; decide, h75, by omega⟩
    by_cases h148 : n < 148
    · exact ⟨148, by dsimp only [js]; decide, h148, by omega⟩
    by_cases h295 : n < 295
    · exact ⟨295, by dsimp only [js]; decide, h295, by omega⟩
    by_cases h587 : n < 587
    · exact ⟨587, by dsimp only [js]; decide, h587, by omega⟩
    by_cases h1173 : n < 1173
    · exact ⟨1173, by dsimp only [js]; decide, h1173, by omega⟩
    by_cases h2345 : n < 2345
    · exact ⟨2345, by dsimp only [js]; decide, h2345, by omega⟩
    by_cases h4689 : n < 4689
    · exact ⟨4689, by dsimp only [js]; decide, h4689, by omega⟩
    by_cases h9377 : n < 9377
    · exact ⟨9377, by dsimp only [js]; decide, h9377, by omega⟩
    by_cases h18752 : n < 18752
    · exact ⟨18752, by dsimp only [js]; decide, h18752, by omega⟩
    by_cases h37502 : n < 37502
    · exact ⟨37502, by dsimp only [js]; decide, h37502, by omega⟩
    by_cases h75001 : n < 75001
    · exact ⟨75001, by dsimp only [js]; decide, h75001, by omega⟩
    by_cases h150001 : n < 150001
    · exact ⟨150001, by dsimp only [js]; decide, h150001, by omega⟩
    by_cases h300001 : n < 300001
    · exact ⟨300001, by dsimp only [js]; decide, h300001, by omega⟩
    exact ⟨600001, by dsimp only [js]; decide, by omega, by omega⟩
  obtain ⟨j,hj,hl,hr⟩ := cover
  have pair := of_decide_eq_true (List.all_eq_true.mp digit j hj)
  exact no_hit (by omega) hl hr pair.2 (certified_digit pair.1 bounds)

end CollisionBound

namespace CollisionWidth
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

private theorem scaled {x : ℝ} (hx : 0 < x) (hx10 : x ≤ 1/10) :
    x < (1+x^2/3)*arctan x ∧ (π+x^2)*arctan x < π*x := by
  have hx1 : x < 1 := by linarith
  have h2 : x^2 ≤ 1/100 := by
    have := pow_le_pow_left₀ hx.le hx10 2
    norm_num at this
    exact this
  have h4 : x^4 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1.le (by decide)
  have hlo : x - x^3/3 + x^5/5 - x^7/7 ≤ arctan x := by
    have h := (atan_bounds hx.le hx1 2).1
    norm_num [sum_range_succ] at h
    linarith only [h]
  have hhi : arctan x ≤ x - x^3/3 + x^5/5 := by
    have h := (atan_bounds hx.le hx1 1).2
    norm_num [sum_range_succ] at h
    linarith only [h]
  constructor
  · have hpos : 0 < 4/45 - 8*x^2/105 - x^4/21 := by linarith only [h2,h4]
    calc
      x < (1+x^2/3)*(x - x^3/3 + x^5/5 - x^7/7) := by
        linarith only [mul_pos (pow_pos hx 5) hpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · have hpx := mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg x)
    have hpos : 0 < π/3 - 1 + x^2/3 - π*x^2/5 - x^4/5 := by
      linarith only [pi_gt_d2,h2,h4,hpx]
    calc
      _ ≤ (π+x^2)*(x - x^3/3 + x^5/5) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ < π*x := by linarith only [mul_pos (pow_pos hx 3) hpos]

theorem third {m : ℝ} (hm : 10 ≤ m) : π / arctan (1/m) < π*m + (π/3)/m := by
  have hm0 : 0 < m := by linarith
  have hx : 0 < 1/m := by positivity
  have hx10 : 1/m ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hm
  rw [div_lt_iff₀ (arctan_pos.mpr hx)]
  calc
    π = π*m*(1/m) := by field_simp
    _ < π*m*((1+(1/m)^2/3)*arctan (1/m)) :=
      mul_lt_mul_of_pos_left (scaled hx hx10).1 (by positivity)
    _ = _ := by field_simp

theorem lower {m : ℝ} (hm : 10 ≤ m) : π*m + 1/m < π / arctan (1/m) := by
  have hm0 : 0 < m := by linarith
  have hx : 0 < 1/m := by positivity
  have hx10 : 1/m ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hm
  rw [lt_div_iff₀ (arctan_pos.mpr hx)]
  calc
    _ = m*((π+(1/m)^2)*arctan (1/m)) := by field_simp
    _ < m*(π*(1/m)) := mul_lt_mul_of_pos_left (scaled hx hx10).2 hm0
    _ = π := by field_simp

end CollisionWidth

namespace CollisionAngle
open Real

private theorem positive_sine {x : ℝ} (low : 0 < x) (high : x < 2*π) :
    x < π ↔ 0 < sin x := by
  refine ⟨sin_pos_of_pos_of_lt_pi low, ?_⟩
  intro h
  by_contra! h'
  have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h')
    (show x-π ≤ π by linarith)
  rw [sin_sub_pi] at hn
  linarith

/-- In this narrow range, the sign of a single imaginary part decides
whether the candidate is below the angular threshold. -/
theorem hit_iff {m : ℝ} {k : ℤ} (hm : 10 ≤ m) (lo : π*m < k)
    (hi : (k : ℝ) < π*m + 2/m) :
    (k : ℝ) < π / arctan (1/m) ↔ 0 < (((m:ℂ) + Complex.I)^k.toNat).im := by
  have hm0 : 0 < m := by linarith
  have hk : 0 < (k : ℝ) := lt_trans (mul_pos pi_pos hm0) lo
  have hk0 : 0 ≤ k := by exact_mod_cast hk.le
  have hkcast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  have ha : 0 < arctan (1/m) := arctan_pos.mpr (by positivity)
  have hsmall : arctan (1/m) < 1/m := by
    simpa only [tan_arctan] using lt_tan ha (arctan_lt_pi_div_two _)
  have high : (k : ℝ) * arctan (1/m) < 2*π := by
    have h₁ : 2/m < 1 := (div_lt_one hm0).mpr (by linarith)
    have h₂ : (1:ℝ) < π*m := by nlinarith only [pi_gt_three,hm]
    apply lt_trans (mul_lt_mul_of_pos_left hsmall hk)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hm0]
    linarith only [hi,h₁,h₂]
  let z := (m:ℂ) + Complex.I
  have hz : 0 < z.re := by simpa [z] using hm0
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have harg : z.arg = arctan (1/m) := by
    have h := arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl hz))
    rw [Complex.tan_arg] at h
    simpa [z] using h.symm
  have hpow := Complex.arg_pow_coe_angle z k.toNat
  rw [harg, ← Real.Angle.natCast_mul_eq_nsmul, hkcast] at hpow
  have hs := congrArg Real.Angle.sin hpow
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Complex.sin_arg] at hs
  rw [lt_div_iff₀ ha, positive_sine (mul_pos hk ha) high, ← hs,
    div_pos_iff_of_pos_right (norm_pos_iff.mpr (pow_ne_zero _ hz0))]

end CollisionAngle

/-
Spacing and propagation of integer hits in the open intervals between
π times a decimal scale and π divided by the arctangent of its reciprocal.
-/
namespace CollisionGap
open Real

private theorem scale {n : ℕ} (hn : 1 ≤ n) : (10:ℝ) ≤ 10^n := by
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hn

private theorem unique {a : ℝ} {x y : ℤ}
    (hx : a < (x:ℝ)) (hx' : (x:ℝ) < a + 1)
    (hy : a < (y:ℝ)) (hy' : (y:ℝ) < a + 1) : x = y := by
  have h₁ : (x:ℝ) < y+1 := by linarith
  have h₂ : (y:ℝ) < x+1 := by linarith
  have h₃ : x < y+1 := by exact_mod_cast h₁
  have h₄ : y < x+1 := by exact_mod_cast h₂
  omega

/-- At scales less than a doubling of the exponent apart,
the later integer must be the earlier one with zeros appended. -/
theorem same_integer
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    {n t : ℕ} {k l : ℤ} (hn : 1 ≤ n) (hnt : n < t) (ht : t < 2*n)
    (hk : π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t)) :
    l = k*10^(t-n) ∧ (10:ℤ) ∣ l := by
  have hd : (0:ℝ) < 10^(t-n) := by positivity
  have hscale : (10:ℝ)^t = 10^n*10^(t-n) := by
    rw [← pow_add, Nat.add_sub_of_le hnt.le]
  have hsmall : (10:ℝ)^(t-n+1) ≤ 10^n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hsmall
  have hr : 2/(10:ℝ)^n * 10^(t-n) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [hsmall, hd]
  have htens := scale (show 1 ≤ t by omega)
  have hr' : 2/(10:ℝ)^t < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [htens]
  have hu : (l:ℝ) < π*10^t + 1 :=
    (hl.2.trans (coarse htens)).trans (by linarith only [hr'])
  have hcast : ((k*10^(t-n) : ℤ):ℝ) = (k:ℝ)*10^(t-n) := by push_cast; try rfl
  have hlo : π*10^t < ((k*10^(t-n) : ℤ):ℝ) := by
    rw [hcast, hscale, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hk.1 hd
  have hhi : ((k*10^(t-n) : ℤ):ℝ) < π*10^t + 1 := by
    rw [hcast, hscale]
    linarith only [hr, mul_lt_mul_of_pos_right (hk.2.trans (coarse (scale hn))) hd]
  have eq := unique hl.1 hu hlo hhi
  refine ⟨eq, ?_⟩
  rw [eq]
  apply dvd_mul_of_dvd_right
  simpa only [pow_one] using pow_dvd_pow (10:ℤ) (by omega : 1 ≤ t-n)

private theorem atan_multiple {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (d : ℕ) (hd : (d:ℝ)*x ≤ 1) : arctan ((d:ℝ)*x) ≤ d * arctan x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hd
    have hu : (d:ℝ)*x ≤ 1 := by linarith only [hd, hx]
    have hprod : (d:ℝ)*x*x < 1 := by
      linarith only [mul_le_mul_of_nonneg_right hu hx, hx']
    rw [Nat.cast_succ]
    calc
      arctan (((d:ℝ)+1)*x) = arctan ((d:ℝ)*x+x) := by rw [add_mul, one_mul]
      _ ≤ arctan ((d:ℝ)*x) + arctan x := by
        rw [Real.arctan_add hprod, Real.arctan_le_arctan_iff, le_div_iff₀ (sub_pos.mpr hprod)]
        have h : 0 ≤ ((d:ℝ)*x+x)*((d:ℝ)*x*x) := by positivity
        linarith only [h]
      _ ≤ (d:ℝ)*arctan x + arctan x := by linarith only [ih hu]
      _ = ((d:ℝ)+1)*arctan x := by ring

/-- Erasing trailing zeros preserves a hit, down to exponent one.
This implication uses no approximation to the arctangent. -/
theorem descend {u t : ℕ} {j l : ℤ} (hu : 1 ≤ u) (hut : u ≤ t)
    (e : l = j*10^(t-u))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t)) :
    π*10^u < (j:ℝ) ∧ (j:ℝ) < π/arctan (1/10^u) := by
  let d : ℕ := 10^(t-u)
  have hd : (0:ℝ) < d := by dsimp [d]; positivity
  have he : (10:ℝ)^t = 10^u*(d:ℝ) := by
    dsimp [d]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hut]
  have el : (l:ℝ) = (j:ℝ)*d := by dsimp [d]; exact_mod_cast e
  have left : π*10^u < (j:ℝ) := by
    have h := hl.1
    rw [he, el, ← mul_assoc] at h
    by_contra! hbad
    exact h.not_ge (mul_le_mul_of_nonneg_right hbad hd.le)
  have hj : (0:ℝ) < j := lt_trans (by positivity) left
  have hscale : (d:ℝ)*(1/(10:ℝ)^t) = 1/10^u := by
    rw [he]
    field_simp
  have hx : 1/(10:ℝ)^t < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [scale (hu.trans hut)]
  have hu' : (d:ℝ)*(1/(10:ℝ)^t) ≤ 1 := by
    rw [hscale, div_le_iff₀ (by positivity)]
    linarith only [scale hu]
  have hat := atan_multiple (by positivity) hx d hu'
  rw [hscale] at hat
  have hupp := (lt_div_iff₀ (Real.arctan_pos.mpr (by positivity))).mp hl.2
  rw [el, mul_assoc] at hupp
  refine ⟨left, (lt_div_iff₀ (Real.arctan_pos.mpr (by positivity))).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hat hj.le) hupp

theorem intermediate
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    {n t : ℕ} {k l : ℤ} (hn : 1 ≤ n) (hnt : n < t) (ht : t < 2*n)
    (hk : π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t))
    {u : ℕ} (hnu : n ≤ u) (hut : u ≤ t) :
    π*10^u < ((k*10^(u-n):ℤ):ℝ) ∧ ((k*10^(u-n):ℤ):ℝ) < π/arctan (1/10^u) := by
  refine descend (hn.trans hnu) hut ?_ hl
  rw [(same_integer coarse hn hnt ht hk hl).1, mul_assoc, ← pow_add,
    show u-n+(t-u)=t-n by omega]

end CollisionGap

open Real

/- For M = 10^n and an integer k just above πM, put d = M(k−πM).
Only k not divisible by ten can witness the first failure.
The interval 0 < d ≤ 1 is wholly inside the forbidden window.
For 1 < d < π/3 an exact Gaussian integer sign test is necessary
and sufficient. Neither condition uses arctangent or a rounded threshold. -/
def H1 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 600001 ≤ n → ¬ 10 ∣ k →
    let m : ℝ := 10^n
    π*m < k → π*m + 1/m < k

def H2 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 600001 ≤ n → ¬ 10 ∣ k →
    let m : ℝ := 10^n
    π*m + 1/m < k → (k:ℝ) < π*m + (π/3)/m →
      (((10:ℂ)^n + Complex.I)^k.toNat).im ≤ 0

theorem sufficient (h1 : H1) (h2 : H2) (n : ℕ) :
    ¬ ∃ k : ℤ, π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 600000
    · exact CollisionBound.finite_collision small
    rintro ⟨k, start, stop⟩
    have nd : ¬ 10 ∣ k := by
      rintro ⟨j,hj⟩
      have e : k = j * 10^(n-(n-1)) := by
        rw [show n-(n-1)=1 by omega, pow_one, mul_comm, hj]
      exact ih (n-1) (by omega) ⟨j,CollisionGap.descend (by omega) (by omega) e ⟨start,stop⟩⟩
    have large : (10:ℝ) ≤ 10^n := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (by omega : 1 ≤ n)
    have tight := h1 n k (by omega) nd start
    have upper := stop.trans (CollisionWidth.third large)
    have closed := h2 n k (by omega) nd tight upper
    have pos := (CollisionAngle.hit_iff large start (stop.trans (CollisionBound.coarse large))).mp stop
    push_cast at pos
    exact (not_lt.mpr closed) pos

theorem necessary
    (valid : ∀ n : ℕ, ¬ ∃ k : ℤ, π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n)) :
    H1 ∧ H2 := by
  constructor
  · intro n k hn _
    dsimp only
    intro start
    have large : (10:ℝ) ≤ 10^n := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (by omega : 1 ≤ n)
    exact lt_of_lt_of_le (CollisionWidth.lower large)
      (not_lt.mp (fun h => valid n ⟨k,start,h⟩))
  · intro n k hn _
    dsimp only
    intro lower upper
    have large : (10:ℝ) ≤ 10^n := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (by omega : 1 ≤ n)
    have lo : π*10^n < (k:ℝ) := lt_trans (lt_add_of_pos_right _ (by positivity : 0 < 1/(10:ℝ)^n)) lower
    have hi : (k:ℝ) < π*10^n + 2/10^n := by
      apply lt_trans upper
      gcongr
      linarith [pi_lt_four]
    apply le_of_not_gt
    intro pos
    apply valid n
    refine ⟨k,lo,(CollisionAngle.hit_iff large lo hi).mpr ?_⟩
    push_cast
    exact pos

theorem main : H1 → H2 → type_of% @OeisA11545.conjecture2 := by
  intro h1 h2 n
  simpa only [Nat.cast_id] using sufficient h1 h2 n

end OMA.R_OeisA11545_conjecture2_R3
