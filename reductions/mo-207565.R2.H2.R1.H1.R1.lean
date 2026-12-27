import OMAReductions.R_mo_207565_R2_H2_R1

-- Reduction mo-207565.R2.H2.R1.H1.R1 of step mo-207565.R2.H2.R1.H1
-- Credit: @V16-git

/-!
# Two bands of the second binomial moment of signed gaps

Put x j = (-1)^j (p_{j+1} - p_j), starting with p_0 = 2.
At m = k+2 the full combination of three differences is, up to sign,
the binomial moment with weight ((m-2j)^2-m) divided by m(m-1).
Separate the two signs of the weight. Each hypothesis concerns only one
band of one row, with nonnegative weights on the signed gaps.

To return to the truncated rows it matters that m-1 = k+1.
We bound the discarded parts of row n by 2^n/(2n²) for every n ≥ 102,
using geometric decay of the binomial coefficients on the two tails,
different prime bounds on each side and an explicit initial segment.
The extra unit in k+1 then covers all three truncation errors.
-/
namespace OMA.R_mo_207565_R2_H2_R1_H1_R1

open Finset OMA.S_mo_207565

/-- Bound for the central band of signed prime gaps under a nonnegative weight. -/
def H1 : Prop :=
  let x := fun j : ℕ => (-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)
  ∀ m : ℕ, 103 ≤ m →
    |∑ j ∈ range (m+1), (m.choose j:ℤ)*(max ((m:ℤ)-((m:ℤ)-2*j)^2) 0*x j)| ≤
      2*(m:ℤ)*2^m

/-- Bound for the two outer bands, weighted by the excess squared distance. -/
def H2 : Prop :=
  let x := fun j : ℕ => (-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)
  ∀ m : ℕ, 103 ≤ m →
    |∑ j ∈ range (m+1), (m.choose j:ℤ)*(max (((m:ℤ)-2*j)^2-m) 0*x j)| ≤
      2*(m:ℤ)*2^m

lemma inside_step (n i : ℕ) (hi : 4*i ≤ n) :
    3*(n+1).choose i ≤ 4*n.choose i := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-i by omega)
  rw [mul_assoc,← Nat.choose_mul_succ_eq,mul_assoc]
  rw [mul_left_comm 3,mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

lemma block_max (q n : ℕ) (hn : 4*q ≤ n) :
    n.choose q*2^(4*q) ≤ (4*q).choose q * 2^n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [pow_succ 2 n,← mul_assoc]
    have hs : (n+1).choose q ≤ 2*n.choose q := by
      have := inside_step n q hn
      omega
    apply (Nat.mul_le_mul_right _ hs).trans
    rw [mul_assoc,mul_comm 2]
    exact Nat.mul_le_mul_right _ ih

lemma block_step (q : ℕ) :
    27*(4*(q+1)).choose (q+1) ≤ 256*(4*q).choose q := by
  have he : (4*(q+1)).choose (q+1) = 4*(4*q+3).choose q := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q+1 by omega)
    rw [show 4*(q+1) = 4*q+3+1 by omega,← Nat.add_one_mul_choose_eq]; ring
  rw [he]
  linarith only [inside_step (4*q) q le_rfl, inside_step (4*q+1) q (by omega),
    inside_step (4*q+2) q (by omega)]

lemma geometric (q : ℕ) (hq : 35 ≤ q) :
    2*(4*q+3)^4*(4*q).choose q ≤ 2^(4*q) := by
  induction q,hq using Nat.le_induction with
  | base => rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ q hq ih =>
    have he : 2*(4*(q+1)+3)^4*256 ≤ 2*(4*q+3)^4*16*27 := by
      have hh : 10*(4*(q+1)+3) ≤ 11*(4*q+3) := by omega
      have hs := Nat.pow_le_pow_left hh 4
      rw [mul_pow,mul_pow] at hs
      linarith only [hs, Nat.zero_le ((4*q+3)^4)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<27)
    calc
      _ = 2*(4*(q+1)+3)^4*(27*(4*(q+1)).choose (q+1)) := by ring
      _ ≤ 2*(4*(q+1)+3)^4*(256*(4*q).choose q) := Nat.mul_le_mul_left _ (block_step q)
      _ = (2*(4*(q+1)+3)^4*256)*(4*q).choose q := by ring
      _ ≤ (2*(4*q+3)^4*16*27)*(4*q).choose q := Nat.mul_le_mul_right _ he
      _ = (16*27)*(2*(4*q+3)^4*(4*q).choose q) := by ring
      _ ≤ (16*27)*2^(4*q) := Nat.mul_le_mul_left _ ih
      _ = 27*2^(4*(q+1)) := by rw [Nat.mul_succ 4 q,pow_add]; ring

lemma high_binom (n : ℕ) (hn : 140 ≤ n) : 2*n^4*n.choose (n/4) ≤ 2^n := by
  let q := n/4
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (4*q))
  rw [mul_assoc (2*n^4),mul_comm (2^n)]
  calc
    _ ≤ 2*(4*q+3)^4 * ((4*q).choose q*2^n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold q; omega) _))
      (block_max q n (by unfold q; omega))
    _ ≤ 2^(4*q)*2^n := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (geometric q (by unfold q; omega))

lemma count_lb (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i a =>
      if 2 ≤ i ∧ Nat.gcd i (Nat.factorial (i-1)) = 1 then a+1 else a) n
      ≤ Nat.count Nat.Prime n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.count_succ]
    dsimp only
    split
    · rename_i hh
      have hp : Nat.Prime n := by
        have h₂ := hh.1
        by_contra h
        have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
        have hq := Nat.minFac_prime (by omega : n ≠ 1)
        have hu : n.minFac ≤ n-1 := by
          have := hq.two_le
          have : n.minFac < n := by nlinarith
          omega
        have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n)
          (Nat.dvd_factorial (Nat.minFac_pos n) hu)
        rw [hh.2] at hdiv
        exact hq.not_dvd_one hdiv
      rw [if_pos hp]; exact Nat.succ_le_succ ih
    · exact ih.trans (Nat.le_add_right _ _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma early_prime (n : ℕ) (hn : n < 140) :
    Nat.nth Nat.Prime n+Nat.nth Nat.Prime (n/4) ≤ if n < 108 then 730 else 1050 := by
  split
  · have h₁ : Nat.nth Nat.Prime n < 621 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n < 108 by omega) (le_trans (by decide +kernel) (count_lb 621)))
    have h₂ : Nat.nth Nat.Prime (n/4) < 111 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n/4 < 27 by omega) (le_trans (by decide +kernel) (count_lb 111)))
    omega
  · have h₁ : Nat.nth Nat.Prime n < 881 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le hn (le_trans (by decide +kernel) (count_lb 881)))
    have h₂ : Nat.nth Nat.Prime (n/4) < 171 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n/4 < 35 by omega) (le_trans (by decide +kernel) (count_lb 171)))
    omega

lemma early_binom (n : ℕ) (hl : 102 ≤ n) (hu : n < 140) :
    n^2 * n.choose (n/4) * (Nat.nth Nat.Prime n+Nat.nth Nat.Prime (n/4)) ≤ 2^n := by
  have h : ∀ i : Fin 38, let t := i.val + 102; t^2 * Nat.fast_choose t (t/4) * (if t < 108 then 730 else 1050) ≤ 2^t := by
    decide +kernel
  have hh := h ⟨n-102, by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hl, ← Nat.choose_eq_fast_choose] at hh
  exact (Nat.mul_le_mul_left _ (early_prime n hu)).trans hh

lemma four_square_le_two_pow (n : ℕ) (h : 8 ≤ n) : 4 * n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- An explicit bound suffices here. Prime indices start at zero. -/
lemma prime_square (n : ℕ) (hn : 8 ≤ n) : Nat.nth Nat.Prime n ≤ n^2 := by
  have hn' : 0 < n := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (4 : ℝ) * (n : ℝ)^2 ≤ (2 : ℝ)^n := by
    exact_mod_cast four_square_le_two_pow n hn
  have hlog : Real.log ((n : ℝ)^2) ≤ ((n : ℝ)-2)*Real.log 2 := by
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Real.log_pow] at h
    norm_num at h
    rw [Real.log_pow]
    norm_num
    linarith
  have hsucc : Real.log ((n : ℝ)^2 + 1) ≤ (n : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  by_contra! h
  have hc : Nat.primeCounting (n^2) ≤ n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact (Nat.monotone_primeCounting' h).trans_eq (Nat.primeCounting'_nth_eq n)
  have bound := (Chebyshev.psi_ge (n^2)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (n^2))
  rw [Nat.cast_pow] at bound
  have hp : 0 ≤ Real.log ((n : ℝ)^2) := by
    apply Real.log_nonneg
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hc' : (Nat.primeCounting (n^2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
  have hle := (bound.trans (mul_le_mul_of_nonneg_right hc' hp)).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
  have hpos : 0 < (n:ℝ)*Real.log 2 := by positivity
  linarith

lemma tail_weight (n : ℕ) (hn : 102 ≤ n) :
    n^2 * n.choose (n/4) * (Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n/4)) ≤ 2^n := by
  by_cases hm : n < 140
  · exact early_binom _ hn hm
  refine le_trans ?_ (high_binom n (by omega))
  have hp := prime_square n (by omega)
  have hq := (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.div_le_self n 4)).trans hp
  calc
    _ ≤ n^2 * n.choose (n/4) * (n^2+n^2) := Nat.mul_le_mul_left _ (Nat.add_le_add hp hq)
    _ = _ := by ring

/-- On the omitted indices each step towards the centre at least triples the weight. -/
lemma geometric_sum (n t : ℕ) (ht : 4*t ≤ n) :
    2*(∑ j ∈ range t, n.choose j) ≤ n.choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 3*n.choose t ≤ n.choose (t+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
      rw [Nat.choose_succ_right_eq,mul_right_comm,mul_comm _ (n.choose t)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ,mul_add]
    have := ih (by omega)
    omega

lemma tail_sum (n : ℕ) (t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range (n+1), if i < t then (n.choose i : ℤ) else 0) =
      ∑ i ∈ range t, (n.choose i : ℤ) := by
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun i => i < t) = range t := by
    ext i; simp; omega
  rw [he]

lemma tail_right (n : ℕ) (t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range (n+1), if n-i < t then (n.choose i : ℤ) else 0) =
      ∑ i ∈ range t, (n.choose i : ℤ) := by
  rw [← sum_range_reflect,← tail_sum n t ht]
  apply sum_congr rfl
  intro i hi
  have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.choose_symm h]

lemma sharpen (n : ℕ) (hn : 102 ≤ n) :
    let C := ∑ i ∈ range (n+1),
      if n/4 ≤ i ∧ n/4 ≤ n-i then
        (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
    2*(n:ℤ)^2 * |d n-C| ≤ 2^n := by
  intro C
  let t := n/4
  let p := fun j => (Nat.nth Nat.Prime j:ℤ)
  have ht : t ≤ n := Nat.div_le_self _ _
  have he : |d n-C| ≤ (∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t) := by
    unfold d C
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_add]
    calc
      _ ≤ ∑ i ∈ range (n+1),
            ((if i < t then (n.choose i:ℤ) else 0)*p n +
             (if n-i < t then (n.choose i:ℤ) else 0)*p t) := by
        refine sum_le_sum (fun i hi => ?_)
        by_cases h : t ≤ i ∧ t ≤ n-i
        · rw [if_pos h,sub_self,abs_zero]; unfold p; split_ifs <;> positivity
        · rw [if_neg h,sub_zero,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
            Int.abs_natCast,Int.abs_natCast]
          change (n.choose i:ℤ)*p (n-i) ≤ _
          by_cases hl : i < t
          · rw [if_pos hl]
            refine le_add_of_le_of_nonneg ?_ (by unfold p; split <;> positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold p
            exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le n i)
          · have hr : n-i < t := by omega
            rw [if_neg hl,zero_mul,zero_add,if_pos hr]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold p
            exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime hr.le
      _ = _ := by
        rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,tail_right n t ht,tail_sum n t ht]
  have hs : 2*(∑ j ∈ range t, (n.choose j:ℤ)) ≤ n.choose t := by
    exact_mod_cast geometric_sum n t (by unfold t; omega)
  calc
    _ ≤ 2*(n:ℤ)^2*((∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (n:ℤ)^2*(2*∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t) := by ring
    _ ≤ (n:ℤ)^2*(n.choose t:ℤ)*(p n+p t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by unfold p; positivity)
    _ ≤ 2^n := by unfold p t; exact_mod_cast tail_weight n hn

lemma pull_row (m : ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ range (m+1+1), ((m+1).choose j : ℤ) * x j) =
    ∑ j ∈ range (m+1), (m.choose j : ℤ)*(x j+x (j+1)) := by
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_add]
  rw [sum_add_distrib,sum_add_distrib]
  have e : (∑ j ∈ range (m+1), (m.choose j:ℤ)*x j) =
      (∑ j ∈ range (m+1), (m.choose (j+1):ℤ)*x (j+1))+x 0 := by
    rw [← show (∑ j ∈ range (m+1+1), (m.choose j:ℤ)*x j) =
      (∑ j ∈ range (m+1), (m.choose (j+1):ℤ)*x (j+1))+x 0 from by
        rw [sum_range_succ']; simp]
    rw [sum_range_succ _ (m+1)]; simp
  rw [e]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

lemma reflect_d (n : ℕ) :
    d n = (-1:ℤ)^n * ∑ j ∈ range (n+1), (n.choose j:ℤ)*
      ((-1:ℤ)^j*Nat.nth Nat.Prime j) := by
  unfold d
  rw [← sum_range_reflect,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.choose_symm h]
  have hs : (-1:ℤ)^n * (-1:ℤ)^j = (-1:ℤ)^(n-j) := by
    calc
      _ = (-1:ℤ)^(n-j+j)*(-1:ℤ)^j := by rw [Nat.sub_add_cancel h]
      _ = (-1:ℤ)^(n-j)*((-1:ℤ)*(-1))^j := by rw [pow_add,mul_pow,mul_assoc]
      _ = _ := by simp
  rw [← hs]
  ring

lemma as_gaps (n : ℕ) :
    d (n+1) = (-1:ℤ)^n * ∑ j ∈ range (n+1), (n.choose j:ℤ)*
      ((-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)) := by
  rw [reflect_d,pull_row,pow_succ,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [pow_succ]; ring

lemma lower_row (n : ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ range (n+1+1), ((n+1).choose j:ℤ)*(((n:ℤ)+1-j)*x j)) =
    ((n:ℤ)+1)*(∑ j ∈ range (n+1), (n.choose j:ℤ)*x j) := by
  rw [sum_range_succ, Finset.mul_sum]
  simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,mul_zero,add_zero]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := Nat.le_of_lt (mem_range.mp hj)
  have h : (n.choose j:ℤ)*((n:ℤ)+1) = ((n+1).choose j:ℤ)*((n:ℤ)+1-j) := by
    have hh := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n j)
    simpa only [Nat.cast_mul,Nat.cast_sub hj',Nat.cast_add,Nat.cast_one] using hh
  rw [← mul_assoc,← h]
  ring

lemma second_row (n : ℕ) (x : ℕ → ℤ) :
    let R := fun (m : ℕ) (y : ℕ → ℤ) => ∑ i ∈ range (m+1), (m.choose i:ℤ)*y i
    R (n+2) (fun i => ((((n:ℤ)+2)-2*i)^2-((n:ℤ)+2))*x i) =
      ((n:ℤ)+2)*((n:ℤ)+1)*(4*R n x - 4*R (n+1) x + R (n+2) x) := by
  intro R
  let y := fun i => ((n:ℤ)+1-i)*x i
  have hl (m : ℕ) (z : ℕ → ℤ) :
      R (m+1) (fun i => ((m:ℤ)+1-i)*z i) = ((m:ℤ)+1)*R m z :=
    lower_row m z
  have h : R (n+2) (fun i => ((((n:ℤ)+2)-2*i)^2-((n:ℤ)+2))*x i) =
      4 * R (n+2) (fun j => (((n+1:ℕ):ℤ)+1-j)*y j)
        - 4*((n:ℤ)+1)*R (n+2) (fun j => (((n+1:ℕ):ℤ)+1-j)*x j)
        + ((n:ℤ)+2)*((n:ℤ)+1)*R (n+2) x := by
    unfold R
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    dsimp only [y]; push_cast; ring
  rw [h,hl (n+1) y,hl (n+1) x]
  dsimp only [y]
  rw [hl]; push_cast; ring

lemma gap_curve (k : ℕ) :
    let x := fun j : ℕ => (-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)
    let m := k+2
    |∑ j ∈ range (m+1), (m.choose j:ℤ)*((((m:ℤ)-2*j)^2-m)*x j)| =
      ((k:ℤ)+2)*((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| := by
  intro x m
  let r := fun n => ∑ j ∈ range (n+1), (n.choose j:ℤ)*x j
  have hs : 4*d (k+1)+4*d (k+2)+d (k+3) =
      (-1:ℤ)^k * (4*r k-4*r (k+1)+r (k+2)) := by
    have hh (i : ℕ) : d (i+1) = (-1:ℤ)^i*r i := as_gaps i
    rw [hh k,hh (k+1),hh (k+2),pow_succ (-1:ℤ) (k+1),pow_succ]; ring
  have h := second_row k x
  dsimp only at h
  unfold m
  simp only [Nat.cast_add,Nat.cast_ofNat]
  rw [h,hs,abs_mul,abs_of_nonneg (by positivity),abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul]

lemma combine (m : ℕ) (x : ℕ → ℤ)
    (hi : |∑ j ∈ range (m+1), (m.choose j:ℤ)*(max ((m:ℤ)-((m:ℤ)-2*j)^2) 0*x j)| ≤
      2*(m:ℤ)*2^m)
    (ho : |∑ j ∈ range (m+1), (m.choose j:ℤ)*(max (((m:ℤ)-2*j)^2-m) 0*x j)| ≤
      2*(m:ℤ)*2^m) :
    |∑ j ∈ range (m+1), (m.choose j:ℤ)*((((m:ℤ)-2*j)^2-m)*x j)| ≤
      4*(m:ℤ)*2^m := by
  let a := fun j : ℕ => ((m:ℤ)-2*j)^2-m
  have he (j : ℕ) : (m.choose j:ℤ)*(a j*x j) =
      (m.choose j:ℤ)*(max (a j) 0*x j) -
      (m.choose j:ℤ)*(max ((m:ℤ)-((m:ℤ)-2*j)^2) 0*x j) := by
    have hl : max (a j) 0 - max ((m:ℤ)-((m:ℤ)-2*j)^2) 0 = a j := by
      unfold a; omega
    rw [← mul_sub,← sub_mul,hl]
  change |∑ j ∈ range (m+1), (m.choose j:ℤ)*(a j*x j)| ≤ _
  simp_rw [he]
  rw [sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add ho hi).trans_eq (by ring))

lemma full_bound (hi : H1) (ho : H2) (k : ℕ) (hk : 100 < k) :
    ((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| ≤ 4*2^(k+2) := by
  have hh := combine (k+2) _ (hi (k+2) (by omega)) (ho (k+2) (by omega))
  have he := gap_curve k
  dsimp only at he
  rw [he] at hh
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < k+2 by positivity)
  linarith only [hh]

lemma spend (k : ℕ) (a b c : ℤ)
    (h₁ : 2*((k:ℤ)+1)^2*|d (k+1)-a| ≤ 2^(k+1))
    (h₂ : 2*((k:ℤ)+2)^2*|d (k+2)-b| ≤ 2^(k+2))
    (h₃ : 2*((k:ℤ)+3)^2*|d (k+3)-c| ≤ 2^(k+3))
    (h : ((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| ≤ 4*2^(k+2)) :
    (k:ℤ)*|4*a+4*b+c| ≤ 2^(k+4) := by
  have hp (x y : ℤ) (hl : (k:ℤ)+1 ≤ y) :
      2*(k:ℤ)*(k+1)*|x| ≤ 2*y^2*|x| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  replace h₁ := (hp _ _ le_rfl).trans h₁
  replace h₂ := (hp _ _ (by omega)).trans h₂
  replace h₃ := (hp _ _ (by omega)).trans h₃
  have ha : |4*a+4*b+c| ≤ |4*d (k+1)+4*d (k+2)+d (k+3)| +
      (4*|d (k+1)-a|+4*|d (k+2)-b|+|d (k+3)-c|) := by
    rw [abs_le]
    have u := abs_le.mp (le_refl |d (k+1)-a|)
    have v := abs_le.mp (le_refl |d (k+2)-b|)
    have w := abs_le.mp (le_refl |d (k+3)-c|)
    have z := abs_le.mp (le_refl |4*d (k+1)+4*d (k+2)+d (k+3)|)
    constructor <;> linarith only [u,v,w,z]
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k+1 by positivity)
  rw [pow_succ _ (k+3),pow_succ _ (k+2),pow_succ _ (k+1)]
  rw [pow_succ _ (k+2),pow_succ _ (k+1)] at h₃
  rw [pow_succ _ (k+1)] at h₂ h
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k),
    mul_le_mul_of_nonneg_left ha (show (0:ℤ) ≤ k*(k+1) by positivity)]

theorem main : H1 → H2 → OMA.R_mo_207565_R2_H2_R1.H1 := by
  intro hi ho k hk
  have h₁ := sharpen (k+1) (by omega)
  have h₂ := sharpen (k+2) (by omega)
  have h₃ := sharpen (k+3) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂ h₃
  exact spend k _ _ _ h₁ h₂ h₃ (full_bound hi ho k hk)

end OMA.R_mo_207565_R2_H2_R1_H1_R1
