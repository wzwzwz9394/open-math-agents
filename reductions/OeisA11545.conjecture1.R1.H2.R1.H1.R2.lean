import OMAReductions.R_OeisA11545_conjecture1_R1_H2_R1

-- Reduction OeisA11545.conjecture1.R1.H2.R1.H1.R2 of step OeisA11545.conjecture1.R1.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA11545_conjecture1_R1_H2_R1_H1_R2

/- Wolfgang Haken's square-prefix conjecture, as recorded at https://oeis.org/A011545.
Use binary splitting to enclose pi at 600023 decimal places. For both
square roots, a shared list of nonzero digit positions excludes every
index from 4 through 1200001. Direct bounds treat 0 through 3.
For the remaining special case of six following nines, the square root
must have an exact block of m zeros followed by a prescribed six-digit word.
Here m is the integer part of half the index. -/

/-! A rational enclosure by binary splitting of paired arctangent terms.
The second component stores the product of the odd denominators. -/
namespace HakenBound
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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA11545.conjecture1.R1.H2.R1.lean#L222-L277 (via LTS Wiki)
namespace DecimalBlock

theorem scale_at_least_one {a : ℝ} {k j z : ℕ} (ha : 0 ≤ a) (left : k < j) (right : j ≤ 2*k)
    (digit : z%10 ≠ 0) (lower : (z:ℝ) ≤ a*(10:ℝ)^j)
    (upper : a*(10:ℝ)^j < z+1) :
    1 ≤ (10:ℝ)^k*(a*(10:ℝ)^k-⌊a*(10:ℝ)^k⌋₊) := by
  let y := ⌊a*(10:ℝ)^k⌋₊
  have floor_le : (y:ℝ) ≤ a*(10:ℝ)^k := Nat.floor_le (by positivity)
  have power : (10:ℝ)^k * (10:ℝ)^(j-k) = (10:ℝ)^j := by
    rw [← pow_add]; congr 1; omega
  have bound : (y:ℝ)*(10:ℝ)^(j-k) < (z:ℝ)+1 := by
    calc
      _ ≤ (a*(10:ℝ)^k)*(10:ℝ)^(j-k) := mul_le_mul_of_nonneg_right floor_le (by positivity)
      _ = a*(10:ℝ)^j := by rw [mul_assoc,power]
      _ < _ := by exact_mod_cast upper
  have nat_bound : y*10^(j-k) < z+1 := by exact_mod_cast bound
  have div : 10 ∣ y*10^(j-k) :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j-k ≠ 0)) _
  have ne : y*10^(j-k) ≠ z := fun h => digit (Nat.mod_eq_zero_of_dvd (h ▸ div))
  have hn : y*10^(j-k)+1 ≤ z := by omega
  have hr : (y:ℝ)*(10:ℝ)^(j-k)+1 ≤ (z:ℝ) := by exact_mod_cast hn
  have pos : 0 ≤ a*(10:ℝ)^k-(y:ℝ) := sub_nonneg.mpr floor_le
  have small : 1 ≤ (10:ℝ)^(j-k)*(a*(10:ℝ)^k-(y:ℝ)) := by
    have h := hr.trans lower
    rw [←power] at h
    linarith only [h]
  exact small.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by omega : j-k≤k)) pos)

theorem root_interval {P D r j z : ℕ}
    (pic : (P:ℝ) ≤ Real.pi*(10:ℝ)^D ∧ Real.pi*(10:ℝ)^D ≤ ((P+1:ℕ):ℝ))
    (lo : z^2*10^D ≤ P*10^r*(10^j)^2)
    (hi : (P+1)*10^r*(10^j)^2 < (z+1)^2*10^D) :
    (z:ℝ) ≤ √(Real.pi*(10:ℝ)^r)*(10:ℝ)^j ∧
    √(Real.pi*(10:ℝ)^r)*(10:ℝ)^j < (z:ℝ)+1 := by
  have rad : 0 ≤ Real.pi*(10:ℝ)^r := by positivity
  have rad2 := Real.sq_sqrt rad
  have scale : 0 < (10:ℝ)^D := by positivity
  have factor : 0 ≤ (10:ℝ)^r*((10:ℝ)^j)^2 := by positivity
  have lo' : (z:ℝ)^2*(10:ℝ)^D ≤ (P:ℝ)*(10:ℝ)^r*((10:ℝ)^j)^2 := by exact_mod_cast lo
  have hi' : ((P:ℝ)+1)*(10:ℝ)^r*((10:ℝ)^j)^2 < ((z:ℝ)+1)^2*(10:ℝ)^D := by exact_mod_cast hi
  have sq : (√(Real.pi*(10:ℝ)^r)*(10:ℝ)^j)^2 = Real.pi*(10:ℝ)^r*((10:ℝ)^j)^2 := by rw [mul_pow,rad2]
  have a := mul_le_mul_of_nonneg_right pic.1 factor
  have b := mul_le_mul_of_nonneg_right pic.2 factor
  push_cast at b
  have l : (z:ℝ)^2 ≤ (√(Real.pi*(10:ℝ)^r)*(10:ℝ)^j)^2 := by
    apply (mul_le_mul_iff_left₀ scale).mp
    rw [sq]; linarith only [lo',a]
  have h : (√(Real.pi*(10:ℝ)^r)*(10:ℝ)^j)^2 < ((z:ℝ)+1)^2 := by
    apply (mul_lt_mul_iff_left₀ scale).mp
    rw [sq]; linarith only [hi',b]
  constructor
  · exact (sq_le_sq₀ (by positivity) (by positivity)).mp l
  · exact (sq_lt_sq₀ (by positivity) (by positivity)).mp h

end DecimalBlock

theorem square_guard {B a : ℝ} (hb : 0 ≤ B) (ha : 1 ≤ a)
    (gap : 1 ≤ B*(a*B-⌊a*B⌋₊)) : ¬ IsSquare ⌊(a*B)^2⌋₊ := by
  rintro ⟨y, hy⟩
  have large : B ≤ a*B := le_mul_of_one_le_left hb ha
  have yp : 0 ≤ (y:ℝ) := by positivity
  have hsq := Nat.floor_le (sq_nonneg (a*B))
  rw [hy, Nat.cast_mul, ← pow_two] at hsq
  have le : (y:ℝ) ≤ a*B := (sq_le_sq₀ yp (hb.trans large)).mp hsq
  have small := Nat.lt_floor_add_one ((a*B)^2)
  rw [hy, Nat.cast_mul] at small
  have diff : 1 ≤ (a*B+y)*(a*B-y) := calc
    _ ≤ B*(a*B-⌊a*B⌋₊) := gap
    _ ≤ B*(a*B-y) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_floor le)) _) hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [large, yp]) (sub_nonneg.mpr le)
  nlinarith only [diff, small]

theorem exclude {D P N : ℕ} (zs : ℕ → ℕ → ℕ) (js : List ℕ)
    (piBounds : (P:ℝ) ≤ π * 10^D ∧ π * 10^D ≤ ((P+1:ℕ):ℝ))
    (checked : js.all (fun j => [0,1].all (fun r =>
        let z := zs r j
        decide (z%10 ≠ 0 ∧ z^2*10^D ≤ P*10^r*(10^j)^2 ∧
          (P+1)*10^r*(10^j)^2 < (z+1)^2*10^D))) = true)
    (cover : ∀ k : ℕ, 2 ≤ k → k ≤ N → ∃ j ∈ js, k < j ∧ j ≤ 2*k)
    {s : ℕ} (low : 4 ≤ s) (high : s ≤ 2*N+1) :
    ¬ IsSquare ⌊π*(10:ℝ)^s⌋₊ := by
  let k := s/2
  let r := s%2
  obtain ⟨j,hj,hk,hu⟩ := cover k (by omega) (by omega)
  have hr : r ∈ ([0,1] : List ℕ) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked j hj) r hr
  dsimp only at h
  obtain ⟨digit, left, right⟩ := of_decide_eq_true h
  obtain ⟨lo, hi⟩ := DecimalBlock.root_interval piBounds left right
  have gap := DecimalBlock.scale_at_least_one (by positivity) hk hu digit lo hi
  have ar : 1 ≤ √(π*(10:ℝ)^r) := by
    apply Real.one_le_sqrt.mpr
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
      (one_le_pow₀ (by norm_num))
  have eq : (√(π*(10:ℝ)^r)*10^k)^2 = π*(10:ℝ)^s := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, ← pow_mul, ← pow_add,
        show r+k*2 = s by omega]
  rw [← eq]
  exact square_guard (by positivity) ar gap

theorem initial {s : ℕ} (h : s < 4) : ¬ IsSquare ⌊π*(10:ℝ)^s⌋₊ := by
  have hπ := Real.pi_gt_d20
  have hπ' := Real.pi_lt_d20
  rintro ⟨y, hy⟩
  have lo := Nat.floor_le (show 0 ≤ π*(10:ℝ)^s by positivity)
  have hi := Nat.lt_floor_add_one (π*(10:ℝ)^s)
  rw [hy,Nat.cast_mul] at lo hi
  have between (b : ℕ) (lb : (b:ℝ)*b+1 ≤ π*(10:ℝ)^s)
      (ub : π*(10:ℝ)^s < ((b:ℝ)+1)*(b+1)) : False := by
    rcases Nat.lt_or_ge b y with hh | hh
    · have h' : (b:ℝ)+1 ≤ y := by exact_mod_cast hh
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    · have h' : (y:ℝ) ≤ b := by exact_mod_cast hh
      nlinarith [Nat.cast_nonneg (α:=ℝ) y]
  interval_cases s
  · apply between 1 <;> norm_num <;> linarith
  · apply between 5 <;> norm_num <;> linarith
  · apply between 17 <;> norm_num <;> linarith
  · apply between 56 <;> norm_num <;> linarith

/- A nonzero digit strictly after position k and no later than 2k suffices.
All positions are shared by both square roots. The Newton iterations only
supply trial integers. The kernel checks their squared bounds directly. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
theorem finite_prefix {s : ℕ} (hs : s ≤ 1200001) : ¬ IsSquare ⌊π*(10:ℝ)^s⌋₊ := by
  by_cases small : s < 4
  · exact initial small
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
  let roots (r : ℕ) :=
    Nat.rec (motive := fun _ => ℕ) (10^(600001+1))
      (fun _ z => (z + P*10^(599979+r)/z)/2) 24
  let zs (r j : ℕ) := roots r / 10^(600001-j)
  let js : List ℕ := [3, 5, 10, 19, 37, 74, 147, 294, 587, 1173, 2344, 4688, 9376, 18751, 37501, 75002, 150001, 300001, 600001]
  have checked :
      S ≤ 5^(4*2^18) ∧ S ≤ 239^(4*2^16) ∧
      10^10*P + 4*(B+2) ≤ 16*A ∧ 16*(A+2) ≤ 10^10*(P+1) + 4*B ∧
      js.all (fun j => [0,1].all (fun r =>
        let z := zs r j
        decide (z%10 ≠ 0 ∧ z^2*10^600023 ≤ P*10^r*(10^j)^2 ∧
          (P+1)*10^r*(10^j)^2 < (z+1)^2*10^600023))) = true := by
    clear * -
    decide +kernel +revert
  obtain ⟨sizeA,sizeB,low,high,digit⟩ := checked
  have bracket := atan_cell tree (by intros; rfl) (by intros; rfl)
  have f := bracket 5 18 S A (by decide) sizeA rfl
  have g := bracket 239 16 S B (by decide) sizeB rfl
  have bounds := machin 600023 S A B P rfl f g low high
  have cover : ∀ i : ℕ, 2 ≤ i → i ≤ 600000 → ∃ j ∈ js, i < j ∧ j ≤ 2*i := by
    intro i hi hu
    by_cases h3 : i < 3
    · exact ⟨3, by dsimp only [js]; decide, h3, by omega⟩
    by_cases h5 : i < 5
    · exact ⟨5, by dsimp only [js]; decide, h5, by omega⟩
    by_cases h10 : i < 10
    · exact ⟨10, by dsimp only [js]; decide, h10, by omega⟩
    by_cases h19 : i < 19
    · exact ⟨19, by dsimp only [js]; decide, h19, by omega⟩
    by_cases h37 : i < 37
    · exact ⟨37, by dsimp only [js]; decide, h37, by omega⟩
    by_cases h74 : i < 74
    · exact ⟨74, by dsimp only [js]; decide, h74, by omega⟩
    by_cases h147 : i < 147
    · exact ⟨147, by dsimp only [js]; decide, h147, by omega⟩
    by_cases h294 : i < 294
    · exact ⟨294, by dsimp only [js]; decide, h294, by omega⟩
    by_cases h587 : i < 587
    · exact ⟨587, by dsimp only [js]; decide, h587, by omega⟩
    by_cases h1173 : i < 1173
    · exact ⟨1173, by dsimp only [js]; decide, h1173, by omega⟩
    by_cases h2344 : i < 2344
    · exact ⟨2344, by dsimp only [js]; decide, h2344, by omega⟩
    by_cases h4688 : i < 4688
    · exact ⟨4688, by dsimp only [js]; decide, h4688, by omega⟩
    by_cases h9376 : i < 9376
    · exact ⟨9376, by dsimp only [js]; decide, h9376, by omega⟩
    by_cases h18751 : i < 18751
    · exact ⟨18751, by dsimp only [js]; decide, h18751, by omega⟩
    by_cases h37501 : i < 37501
    · exact ⟨37501, by dsimp only [js]; decide, h37501, by omega⟩
    by_cases h75002 : i < 75002
    · exact ⟨75002, by dsimp only [js]; decide, h75002, by omega⟩
    by_cases h150001 : i < 150001
    · exact ⟨150001, by dsimp only [js]; decide, h150001, by omega⟩
    by_cases h300001 : i < 300001
    · exact ⟨300001, by dsimp only [js]; decide, h300001, by omega⟩
    exact ⟨600001, by dsimp only [js]; decide, by omega, by omega⟩
  exact exclude zs js bounds digit cover (by omega) hs

end HakenBound

namespace HakenWord
open Real

private theorem scale_bounds {r : ℕ} (hr : r < 2) :
    let a := √(π*(10:ℝ)^r)
    let c : ℕ := if r = 0 then 282094 else 89206
    1 ≤ a ∧ 2*a*c < 999999 ∧ 1000000.1 < 2*a*((c:ℝ)+1) := by
  have lower := Real.pi_gt_d20
  have upper := Real.pi_lt_d20
  interval_cases r
  · norm_num only [pow_zero,mul_one,if_true,Nat.cast_ofNat]
    have hsq := Real.sq_sqrt (le_of_lt pi_pos)
    have l : 1.77245385 ≤ √π := by nlinarith [Real.sqrt_nonneg π]
    have u : √π ≤ 1.77245386 := by nlinarith [Real.sqrt_nonneg π]
    constructor
    · linarith
    constructor <;> linarith
  · norm_num only [pow_one,reduceCtorEq,if_false,Nat.cast_ofNat]
    have hsq := Real.sq_sqrt (show 0 ≤ π*10 by positivity)
    have l : 5.60499121 ≤ √(π*10) := by nlinarith [Real.sqrt_nonneg (π*10)]
    have u : √(π*10) ≤ 5.60499122 := by nlinarith [Real.sqrt_nonneg (π*10)]
    constructor
    · linarith
    constructor <;> linarith

private theorem scaled_gap {a B y : ℝ} (ha : 1 ≤ a) (hB : 10000 ≤ B) (hy : 0 ≤ y)
    (lo : y^2 + 0.999999 ≤ (a*B)^2) (hi : (a*B)^2 < y^2 + 1) :
    0.999999 ≤ 2*a*(B*(a*B-y)) ∧ 2*a*(B*(a*B-y)) < 1.0000001 := by
  have big : 10000 ≤ a*B := by nlinarith only [ha,hB]
  have pos : 0 ≤ a*B-y := by nlinarith only [lo,hy,big]
  have small : a*B-y < 0.0001 := by
    by_contra! h
    have hmul := mul_le_mul h (show 10000 ≤ a*B+y by linarith)
      (by norm_num) pos
    nlinarith only [hmul,hi]
  have hs : (a*B-y)^2 < 0.0000001 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr small.le)
      (add_nonneg pos (by norm_num : (0:ℝ) ≤ 0.0001))]
  constructor
  · nlinarith only [lo,sq_nonneg (a*B-y)]
  · nlinarith only [hi,hs]

/-- Six nines after a square prefix of π force a block of m zeroes
followed by 282094 in √π, or by 089206 in √(10π). -/
theorem rigidity {s m r y : ℕ} (hs : s = 2*m+r) (hm : 4 ≤ m) (hr : r < 2)
    (sq : ⌊π*(10:ℝ)^s⌋₊ = y^2)
    (tail : ⌊π*(10:ℝ)^(s+6)⌋₊ + 1 = 1000000*(⌊π*(10:ℝ)^s⌋₊ + 1)) :
    ⌊√(π*(10:ℝ)^r)*(10:ℝ)^(2*m+6)⌋₊ =
      10^(m+6)*y + (if r=0 then 282094 else 89206) := by
  let a := √(π*(10:ℝ)^r)
  let B := (10:ℝ)^m
  let c : ℕ := if r=0 then 282094 else 89206
  obtain ⟨ha,hc,hd⟩ := scale_bounds hr
  change 1 ≤ a at ha
  change 2*a*c < 999999 at hc
  change 1000000.1 < 2*a*((c:ℝ)+1) at hd
  have hB : 10000 ≤ B := by
    calc
      (10000:ℝ) = 10^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
  have he : (a*B)^2 = π*(10:ℝ)^s := by
    dsimp [a,B]
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,hs,mul_comm m 2,
      pow_add,mul_assoc,mul_comm ((10:ℝ)^r)]
  have hi : (a*B)^2 < (y:ℝ)^2 + 1 := by
    rw [he]
    have h := ((Nat.floor_eq_iff (by positivity)).mp sq).2
    push_cast at h
    exact h
  have lo : (y:ℝ)^2 + 0.999999 ≤ (a*B)^2 := by
    rw [he]
    rw [sq] at tail
    have ht : (⌊π*(10:ℝ)^(s+6)⌋₊:ℝ) + 1 = 1000000*((y:ℝ)^2 + 1) := by
      exact_mod_cast tail
    have hf := Nat.floor_le (by positivity : 0 ≤ π*(10:ℝ)^(s+6))
    rw [pow_add] at ht hf
    linarith only [ht,hf]
  obtain ⟨hl,hu⟩ := scaled_gap ha hB (Nat.cast_nonneg y) lo hi
  have hp : 0 < 2*a := by linarith
  have l : (c:ℝ) ≤ 1000000*(B*(a*B-y)) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,hc]
  have u : 1000000*(B*(a*B-y)) < (c:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hu,hd]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  change (↑(10^(m+6)*y+c:ℕ) : ℝ) ≤ a*10^(2*m+6) ∧
    a*10^(2*m+6) < (↑(10^(m+6)*y+c:ℕ) : ℝ)+1
  push_cast
  rw [pow_add, pow_add, mul_comm 2 m, pow_mul]
  change B*10^6*y+c ≤ a*(B^2*10^6) ∧ a*(B^2*10^6) < B*10^6*y+c+1
  constructor <;> linarith only [l,u]

end HakenWord

open Real

/- Positions m+1 through 2m must all be zero, and the next six digits
must be 282094 for even indices, 089206 for odd ones. Leading zeros count. -/
def H1 : Prop :=
  ∀ m y : ℕ, 600001 ≤ m → y^2 % 10 ≠ 9 →
    ⌊√π*(10:ℝ)^(2*m+6)⌋₊ ≠ 10^(m+6)*y + 282094

def H2 : Prop :=
  ∀ m y : ℕ, 600001 ≤ m → y^2 % 10 ≠ 9 →
    ⌊√(π*10)*(10:ℝ)^(2*m+6)⌋₊ ≠ 10^(m+6)*y + 89206

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture1_R1_H2_R1.H1 := by
  intro he ho s _
  dsimp only
  intro last tail square
  by_cases small : s ≤ 1200001
  · exact HakenBound.finite_prefix small square
  obtain ⟨y,hy⟩ := square
  rw [← pow_two] at hy
  rw [hy] at last
  have big : 600001 ≤ s/2 := by omega
  have forced := HakenWord.rigidity (m:=s/2) (r:=s%2)
    (by omega : s = 2*(s/2)+s%2) (by omega) (by omega) hy tail
  rcases (by omega : s%2=0 ∨ s%2=1) with hz | hz
  · apply he _ y big last
    simpa [hz] using forced
  · apply ho _ y big last
    simpa [hz] using forced

end OMA.R_OeisA11545_conjecture1_R1_H2_R1_H1_R2
