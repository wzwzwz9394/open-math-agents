import OMAReductions.R_mo_460699_R1

-- Reduction mo-460699.R1.H2.R1 of step mo-460699.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_460699_R1_H2_R1

open Filter Topology Finset

/- Source: James Propp, https://mathoverflow.net/questions/460699
   This is the centered second moment in @yuka30240's reduction.

   Let v(k) be twice the fractional part of 2^i/10^k minus one.
   For digit d in position j from the right, starting at zero,
     2d - 9 = 10 v(j+1) - v(j).
   Writing Q(k) = 3 v(k)^2 - 1, the exact score identity is
     3 ((2d-9)^2 - 33) = 101 Q(j+1) - (Q(j+1) - Q(j))
                         - 2 (30 v(j+1) v(j) - 1).
   The middle term telescopes. In the first n complete powers,
   omit up to floor(sqrt n) columns from each end of each numeral.
   The error is at most n (528 floor(sqrt n) + 4) before division
   by n^2. In every retained position the powers of two in both
   denominators cancel, leaving remainders modulo powers of five.

   H1 and H2 are open estimates on this interior region. No independence
   of neighboring remainders is assumed. The factor 30 reflects the
   correlation of a centered uniform variable with its decimal shift. -/

-- No digits are padded on the left. The sum ignores their order.
private theorem positions (F : ℕ → ℤ) (x : ℕ) :
    (((Nat.digits 10 x).map F).sum : ℝ) =
      ∑ j ∈ range (Nat.digits 10 x).length, (F (x / 10^j % 10) : ℝ) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.cast_add]
    rw [sum_range_succ', ih (x / 10) (by omega), add_comm]
    simp only [Nat.div_div_eq_div_mul, ← pow_succ', pow_zero, Nat.div_one]

private theorem centered (x j : ℕ) :
    let v := fun k : ℕ => 2 * ((x % 10^k : ℕ) : ℝ) / 10^k - 1
    2 * ((x / 10^j % 10 : ℕ) : ℝ) - 9 = 10 * v (j+1) - v j := by
  intro v
  have split := Nat.mod_add_div (x % (10^j * 10)) (10^j)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← pow_succ] at split
  have e : ((x % 10^j : ℕ) : ℝ) + 10^j * ((x / 10^j % 10 : ℕ) : ℝ) =
      ((x % 10^(j+1) : ℕ) : ℝ) := by exact_mod_cast split
  dsimp only [v]
  rw [← e, pow_succ]
  field_simp
  ring

private theorem cancel_twos (i k : ℕ) (hk : k ≤ i) :
    2 * (((2^i) % 10^k : ℕ) : ℝ) / 10^k - 1 =
      2 * ((2^(i-k) % 5^k : ℕ) : ℝ) / 5^k - 1 := by
  have hm : 2^i % 10^k = 2^k * (2^(i-k) % 5^k) := by
    rw [show (2:ℕ)^i = 2^k * 2^(i-k) by rw [← pow_add, Nat.add_sub_of_le hk],
      show (10:ℕ)^k = 2^k * 5^k by rw [← mul_pow]; rfl, Nat.mul_mod_mul_left]
  rw [hm, show (10:ℝ)^k = 2^k * 5^k by rw [← mul_pow]; norm_num]
  push_cast
  field_simp

private theorem centered_le (x k : ℕ) :
    |2 * ((x % 10^k : ℕ) : ℝ) / 10^k - 1| ≤ 1 := by
  have hn : 0 ≤ ((x % 10^k : ℕ) : ℝ) := by positivity
  have h : ((x % 10^k : ℕ) : ℝ) < 10^k := by
    exact_mod_cast Nat.mod_lt x (by positivity : 0 < 10^k)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

-- The identity is valid for any row of centered remainders v.
-- The 101 comes from shifting the square term by one cell.
private theorem trim (L r : ℕ) (w v : ℕ → ℝ)
    (ident : ∀ j, w j = 10 * v (j+1) - v j)
    (bounded : ∀ j, |v j| ≤ 1) :
    let S := Ico r (L-r)
    |3 * (∑ j ∈ range L, ((w j)^2 - 33)) -
      (101 * (∑ j ∈ S, (3 * v (j+1)^2 - 1)) -
        2 * (∑ j ∈ S, (30 * v (j+1) * v j - 1)))| ≤
      528 * (r : ℝ) + 4 := by
  intro S
  let Q := fun j => 3 * v j ^ 2 - 1
  let C := fun j => 30 * v (j+1) * v j - 1
  let T := fun j => 101 * Q (j+1) - 2 * C j
  have boundQ (j) : |Q j| ≤ 2 := by
    have h := abs_le.mp (bounded j)
    dsimp only [Q]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v j)]
  have boundT (j) : |T j| ≤ 264 := by
    have h : |v (j+1) * v j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (bounded _) (bounded _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hq := abs_le.mp (boundQ (j+1))
    have hp := abs_le.mp h
    dsimp only [T,C]
    rw [abs_le]
    constructor <;> linarith
  have total : 3 * (∑ j ∈ range L, ((w j)^2 - 33)) =
      (∑ j ∈ range L, T j) - (Q L - Q 0) := by
    rw [← sum_range_sub Q L, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ident]
    dsimp only [T,C,Q]
    ring
  have sub : S ⊆ range L := by
    intro j hj
    obtain ⟨_,hu⟩ := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  have short : (range L \ S).card ≤ 2 * r := by
    rw [card_sdiff_of_subset sub, card_range, Nat.card_Ico]
    omega
  have omitBound : |∑ j ∈ range L \ S, T j| ≤ 528 * (r:ℝ) := calc
    _ ≤ ∑ j ∈ range L \ S, |T j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range L \ S, (264:ℝ) := sum_le_sum (fun j _ => boundT j)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hs : ((range L \ S).card : ℝ) ≤ 2 * (r:ℝ) := by exact_mod_cast short
      linarith
  have keep : 101 * (∑ j ∈ S, (3 * v (j+1)^2 - 1)) -
      2 * (∑ j ∈ S, (30 * v (j+1) * v j - 1)) = ∑ j ∈ S, T j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
  rw [total, keep, sub_right_comm, ← sum_sdiff_eq_sub sub]
  apply (abs_sub _ _).trans
  exact add_le_add omitBound ((abs_sub _ _).trans (by linarith [boundQ L, boundQ 0]))

private theorem row_bound (i r : ℕ) (hr : 0 < r) :
    let t := fun i k : ℕ => 2 * ((2^(i-k) % 5^k : ℕ) : ℝ) / 5^k - 1
    let S := Ico r (Nat.log 10 (2^i) + 1 - r)
    |3 * ((((Nat.digits 10 (2 ^ i)).map fun x : ℕ => (2 * (x : ℤ) - 9) ^ 2 - 33).sum : ℤ) : ℝ) -
      (101 * (∑ j ∈ S, (3 * t i (j+1)^2 - 1)) -
        2 * (∑ j ∈ S, (30 * t i (j+1) * t i j - 1)))| ≤
      528 * (r : ℝ) + 4 := by
  intro t S
  let v := fun k : ℕ => 2 * ((2^i % 10^k : ℕ) : ℝ) / 10^k - 1
  let w := fun j : ℕ => 2 * ((2^i / 10^j % 10 : ℕ) : ℝ) - 9
  let L := (Nat.digits 10 (2^i)).length
  have len : L = Nat.log 10 (2^i) + 1 :=
    Nat.length_digits 10 (2^i) (by decide) (by positivity)
  have cutoff (j) (hj : j ∈ S) : j+1 ≤ i := by
    have h := (OMA.R_mo_460699_R1.digit_length_bounds i).2
    change L ≤ i+1 at h
    obtain ⟨_,h'⟩ := mem_Ico.mp hj
    omega
  have sq : (∑ j ∈ S, (3 * t i (j+1)^2 - 1)) = ∑ j ∈ S, (3 * v (j+1)^2 - 1) := by
    apply sum_congr rfl
    intro j hj
    rw [show v (j+1) = t i (j+1) from cancel_twos i _ (cutoff j hj)]
  have pr : (∑ j ∈ S, (30 * t i (j+1) * t i j - 1)) =
      ∑ j ∈ S, (30 * v (j+1) * v j - 1) := by
    apply sum_congr rfl
    intro j hj
    have h := cutoff j hj
    rw [show v (j+1) = t i (j+1) from cancel_twos i _ h,
      show v j = t i j from cancel_twos i _ (by omega)]
  have digits : ((((Nat.digits 10 (2 ^ i)).map fun x : ℕ => (2 * (x : ℤ) - 9) ^ 2 - 33).sum : ℤ) : ℝ) =
      ∑ j ∈ range L, ((w j)^2 - 33) := by
    rw [positions]
    apply sum_congr rfl
    intro j _
    dsimp only [w]
    push_cast
    rfl
  rw [digits, sq, pr, show S = Ico r (L-r) by rw [len]]
  exact trim L r w v (centered (2^i)) (centered_le (2^i))

-- The error is subquadratic even with a growing number of discarded columns.
private theorem trim_error :
    Tendsto (fun n : ℕ => (n : ℝ) * (528 * (Nat.sqrt n : ℝ) + 4) / (n:ℝ)^2)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (ht.sqrt.const_mul 528).add (ht.const_mul 4)
  simp only [Real.sqrt_zero, mul_zero, add_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := by positivity
  have t : (Nat.sqrt n : ℝ) / n ≤ Real.sqrt (1 / (n:ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Nat.sqrt n:ℝ) / n)]
    apply Real.sqrt_le_sqrt
    have hz : (Nat.sqrt n:ℝ)^2 ≤ n := by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le n
    field_simp
    exact hz
  calc
    _ = 528 * ((Nat.sqrt n : ℝ) / n) + 4 * (1 / (n:ℝ)) := by field_simp
    _ ≤ _ := by gcongr

private theorem aggregate (R Q C : ℕ → ℕ → ℝ)
    (row : ∀ i r : ℕ, 0 < r → |3 * R i r - (101 * Q i r - 2 * C i r)| ≤
      528 * (r:ℝ) + 4)
    (hq : Tendsto (fun n : ℕ => (∑ i ∈ range n, Q i n.sqrt) / (n:ℝ)^2) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, C i n.sqrt) / (n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, R i n.sqrt) / (n:ℝ)^2) atTop (𝓝 0) := by
  let E := fun i r => 3 * R i r - (101 * Q i r - 2 * C i r)
  have err : Tendsto (fun n : ℕ => (∑ i ∈ range n, E i n.sqrt) / (n:ℝ)^2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) trim_error
    simp only [Function.comp_apply, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ ∑ i ∈ range n, |E i n.sqrt| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, (528 * (n.sqrt:ℝ) + 4) := by
        apply sum_le_sum
        intro i hi
        exact row i _ (Nat.sqrt_pos.mpr (Nat.zero_lt_of_lt (mem_range.mp hi)))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h := (err.add ((hq.const_mul 101).sub (hc.const_mul 2))).div_const 3
  simp only [mul_zero, sub_zero, add_zero, zero_div] at h
  apply h.congr'
  filter_upwards with n
  simp only [E, sum_sub_distrib, ← mul_sum]
  ring

-- Single-scale second moment of the centered fractional remainders.
def H1 : Prop :=
  let t := fun i k : ℕ => 2 * ((2^(i-k) % 5^k : ℕ) : ℝ) / 5^k - 1
  let S := fun i r : ℕ => Ico r (Nat.log 10 (2^i) + 1 - r)
  Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, ∑ j ∈ S i n.sqrt, (3 * t i (j+1)^2 - 1)) / (n:ℝ)^2)
    atTop (𝓝 0)

-- Correlation between adjacent scales, centered at 1/30.
def H2 : Prop :=
  let t := fun i k : ℕ => 2 * ((2^(i-k) % 5^k : ℕ) : ℝ) / 5^k - 1
  let S := fun i r : ℕ => Ico r (Nat.log 10 (2^i) + 1 - r)
  Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, ∑ j ∈ S i n.sqrt, (30 * t i (j+1) * t i j - 1)) / (n:ℝ)^2)
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_460699_R1.H2 := by
  intro h₁ h₂
  let t := fun i k : ℕ => 2 * ((2^(i-k) % 5^k : ℕ) : ℝ) / 5^k - 1
  let S := fun i r : ℕ => Ico r (Nat.log 10 (2^i) + 1 - r)
  let R := fun (i _r : ℕ) => ((((Nat.digits 10 (2 ^ i)).map fun x : ℕ => (2 * (x : ℤ) - 9) ^ 2 - 33).sum : ℤ) : ℝ)
  let Q := fun i r => ∑ j ∈ S i r, (3 * t i (j+1)^2 - 1)
  let C := fun i r => ∑ j ∈ S i r, (30 * t i (j+1) * t i j - 1)
  have h := aggregate R Q C row_bound h₁ h₂
  unfold OMA.R_mo_460699_R1.H2
  simp only [Int.cast_sum]
  exact h

end OMA.R_mo_460699_R1_H2_R1
