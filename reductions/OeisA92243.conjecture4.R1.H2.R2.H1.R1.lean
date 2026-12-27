import OMAReductions.R_OeisA92243_conjecture4_R1_H2_R2

-- Reduction OeisA92243.conjecture4.R1.H2.R2.H1.R1 of step OeisA92243.conjecture4.R1.H2.R2.H1
-- Credit: @MonMothma1ABY

/-!
## Square blocks of comparisons

For indices in (j², (j+1)²], separate the average of the comparison signs
from their first moment about the center j²+j+1. The first condition uses
ordinary counts of local prime patterns. It discards the positions of the
comparisons inside each block. The second uses centered positions, so a
constant added to all scores in one block has no effect on it.

Three estimates transfer these data to the weighted sum.

* Replacing the two endpoint weights of a pair by a common block weight
  contributes a boundary term of favorable sign. Nonconsecutive pairs cancel.
* A Chebyshev bound controls the total cost of omitting distant pairs.
* The constant and linear terms for the reciprocal square root leave a
  summable remainder. Only positive first moments need an upper bound.
-/

namespace OMA.R_OeisA92243_conjecture4_R1_H2_R2_H1_R1

open Finset Nat
open scoped Classical


/-- Average a count of short pairs over each block of 2j+1 primes. A pair
contributes +1 if the right endpoint has no closer prime, -1 if the left
endpoint has no closer prime, and zero if both or neither qualify. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let free (x h : ℕ) : ℝ :=
    if (∀ a : ℕ, 0 < a → a < h → ¬Nat.Prime (x-a) ∧ ¬Nat.Prime (x+a)) then 1 else 0
  let countPairs (j : ℕ) :=
    ∑ x ∈ (Ioc (p (j^2)) (p ((j+1)^2))).filter Nat.Prime,
      ∑ h ∈ Icc 1 (j * (Nat.log 2 j + 1)^3),
        if Nat.Prime (x-h) then free x h - free (x-h) h else 0
  ∃ A : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
    -A ≤ ∑ j ∈ Icc 1 n, countPairs j / (2 * (j:ℝ) + 1)

/-- A one-sided mean square estimate. The centered coefficients sum to zero
on every block, so this measures position within blocks independently of
any constant bias on a block. Only positive moments can lower the score. -/
def H2 : Prop :=
  let M (j : ℕ) :=
    ∑ k ∈ Ioc (j^2) ((j+1)^2), ((k:ℝ) - ((j:ℝ)^2 + j + 1)) *
      (((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∑ j ∈ Icc 1 (r^4), (max (M j) 0)^2 ≤ C^2 * r^18
lemma smooth (t z : ℝ) (ht : 0 < t) (hz : 2 ≤ z) (low : t-1 ≤ z) (hi : z ≤ t+1) :
    |2 / z - 2 / t + (z^2 - t^2 - 3) / t^3| ≤ 3 / t^3 := by
  have p : 0 < z := by linarith
  have q : (z-t)^2 ≤ 1 := by nlinarith
  have up : (z-t)^2 * (z+2*t) ≤ 4*z :=
    (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ z+2*t)).trans (by linarith)
  have nn : 0 ≤ (z-t)^2 * (z+2*t) := by positivity
  have eq : 2 / z - 2 / t + (z^2 - t^2 - 3) / t^3 =
      ((z-t)^2 * (z+2*t) / z - 3) / t^3 := by
    field_simp; ring
  rw [eq,abs_div, abs_of_pos (show 0 < t^3 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  have ge := div_nonneg nn p.le
  have le := (div_le_iff₀ p).mpr up
  constructor <;> linarith


/- Decompose the reciprocal square root into a block average, the first
centered moment, and a remainder summable over all square blocks. -/
set_option maxHeartbeats 3600000 in
lemma square_blocks (x : ℕ → ℝ) (hx : ∀ k, |x k| ≤ 1)
    (coarseBound : ∃ A : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      -A ≤ ∑ j ∈ Icc 1 n, (∑ k ∈ Ioc (j^2) ((j+1)^2), x k) / (2*(j:ℝ)+1))
    (momentBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      ∑ j ∈ Icc 1 (r^4), (max (∑ k ∈ Ioc (j^2) ((j+1)^2),
        ((k:ℝ) - ((j:ℝ)^2+j+1)) * x k) 0)^2 ≤ C^2*r^18) :
    ∃ D : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ -D ≤ ∑ k ∈ Ioc 1 n, x k / Real.sqrt k := by
  let block (j : ℕ) : Finset ℕ := Ioc (j^2) ((j+1)^2)
  let width (j : ℕ) : ℝ := 2 * (j:ℝ) + 1
  let offset (j k : ℕ) : ℝ := (k:ℝ) - ((j:ℝ)^2 + j + 1)
  have width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
  have block_size (j : ℕ) : ((block j).card : ℝ) = width j := by
    have e : (j+1)^2 - j^2 = 2*j+1 := by
      rw [show (j+1)^2=j^2+(2*j+1) by ring, Nat.add_sub_cancel_left]
    unfold block width
    rw [Nat.card_Ioc,e]
    push_cast
    rfl
  have linear_weight (j k : ℕ) (hj : 1 ≤ j) (hk : k ∈ block j) :
      |1 / Real.sqrt k - 2 / width j + 4 * offset j k / (width j)^3| ≤
        3 / (width j)^3 := by
    obtain ⟨l,u⟩ := mem_Ioc.mp hk
    have lower : (j:ℝ)^2 ≤ k := by exact_mod_cast l.le
    have upper : (k:ℝ) ≤ ((j:ℝ)+1)^2 := by exact_mod_cast u
    have rootLow := Real.sqrt_le_sqrt lower
    have rootHi := Real.sqrt_le_sqrt upper
    rw [Real.sqrt_sq (by positivity)] at rootLow rootHi
    have ge : (1:ℝ) ≤ j := by exact_mod_cast hj
    have h := smooth (width j) (2*Real.sqrt k) (width_pos j)
      (by linarith) (by unfold width; linarith) (by unfold width; linarith)
    rw [show 2 / (2*Real.sqrt k) = 1 / Real.sqrt k by
          rw [← div_div, div_self (by norm_num : (2:ℝ) ≠ 0)],
        show (2*Real.sqrt k)^2 - width j ^2 - 3 = 4 * offset j k by
          unfold offset width
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring] at h
    exact h
  let mean (f : ℕ → ℝ) (j : ℕ) := (∑ k ∈ block j, f k) / width j
  let moment (f : ℕ → ℝ) (j : ℕ) := ∑ k ∈ block j, offset j k * f k
  let correction (f : ℕ → ℝ) (j : ℕ) := 4 * moment f j / (width j)^3
  let runningSum (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Ioc 1 n, f k / Real.sqrt k
  have error_one (f : ℕ → ℝ) (j : ℕ) (hf : ∀ k, |f k| ≤ 1) (hj : 1 ≤ j) :
      |(∑ k ∈ block j, f k / Real.sqrt k) - 2*mean f j + correction f j| ≤
        3/(j:ℝ) - 3/((j:ℝ)+1) := by
    let t := width j
    have tp : 0 < t := width_pos j
    have jp : (0:ℝ)<j := by exact_mod_cast hj
    have eq : (∑ k ∈ block j, f k / Real.sqrt k) - 2*mean f j + correction f j =
        ∑ k ∈ block j, f k * (1 / Real.sqrt k - 2 / t + 4 * offset j k / t^3) := by
      unfold mean correction moment t
      rw [← mul_div_assoc, Finset.mul_sum, sum_div, Finset.mul_sum, sum_div,
          ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ block j, 3/t^3 := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf k)).trans (linear_weight j k hj hk)
      _ = 3/t^2 := by
        rw [sum_const,nsmul_eq_mul,block_size]
        change t * _ = _
        field_simp
      _ ≤ _ := by
        have h : (j:ℝ)*(j+1) ≤ t^2 := by unfold t width; nlinarith
        calc
          _ ≤ 3 / ((j:ℝ)*(j+1)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h
          _ = _ := by field_simp; ring
  have cut_step (f : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) :
      runningSum f ((j+1)^2) = runningSum f (j^2) + ∑ k ∈ block j, f k / Real.sqrt k := by
    have l : 1 ≤ j^2 := by exact Nat.one_le_pow _ _ hj
    have r : j^2 ≤ (j+1)^2 := by gcongr; omega
    have eq : Ioc 1 ((j+1)^2) = Ioc 1 (j^2) ∪ block j := by
      ext k; simp only [block, mem_union, mem_Ioc]; omega
    have dis : Disjoint (Ioc 1 (j^2)) (block j) := by
      rw [Finset.disjoint_left]
      intro k hk hm
      exact (not_lt.mpr (mem_Ioc.mp hk).2) (mem_Ioc.mp hm).1
    unfold runningSum
    rw [eq, sum_union dis]
  have error_total (f : ℕ → ℝ) (n : ℕ) (hf : ∀ k, |f k| ≤ 1) :
      |runningSum f ((n+1)^2) - 2*(∑ j ∈ Icc 1 n, mean f j) +
          (∑ j ∈ Icc 1 n, correction f j)| ≤ 3 - 3/((n:ℝ)+1) := by
    induction n with
    | zero => simp [runningSum]
    | succ n ih =>
      have h := error_one f (n+1) hf (by omega)
      rw [Nat.cast_succ] at h
      rw [cut_step f (n+1) (by omega), sum_Icc_succ_top (by omega : 1 ≤ n+1),
        sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_succ]
      have u := abs_le.mp ih
      have v := abs_le.mp h
      rw [abs_le]
      constructor <;> linarith only [u.1,u.2,v.1,v.2]

  -- On r^4 ≤ j < (2r)^4 Cauchy-Schwarz gives a bound proportional
  -- to 1/r. Summing this on r = 1, 2, 4, ... bounds all corrections.
  let excess (f : ℕ → ℝ) (j : ℕ) : ℝ := max (moment f j) 0
  let control (f : ℕ → ℝ) (C : ℝ) : Prop :=
    ∀ r : ℕ, ∑ j ∈ Icc 1 (r^4), (excess f j)^2 ≤ C^2 * r^18
  have mean_shell (f : ℕ → ℝ) (r : ℕ) (C : ℝ) (cp : 0 ≤ C)
      (hr : 1 ≤ r) (h : control f C) :
      ∑ j ∈ Ico (r^4) ((2*r)^4), max (correction f j) 0 ≤ 2048*C/r := by
    let B := Ico (r^4) ((2*r)^4)
    have rp : (0:ℝ) < r := by exact_mod_cast hr
    have pos : 1 ≤ r^4 := Nat.one_le_pow _ _ hr
    have sub : B ⊆ Icc 1 ((2*r)^4) := by
      intro j hj
      obtain ⟨l,u⟩ := mem_Ico.mp hj
      exact mem_Icc.mpr ⟨pos.trans l, u.le⟩
    have card : (B.card:ℝ) ≤ (2*(r:ℝ))^4 := by
      have k := card_le_card sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at k
      exact_mod_cast k
    have energy : (∑ j ∈ B, (excess f j)^2) ≤ C^2 * (2*(r:ℝ))^18 := by
      refine (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sq_nonneg (excess f j))).trans ?_
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using h (2*r)
    have total : (∑ j ∈ B, excess f j) ≤ 2048*C*(r:ℝ)^11 := by
      have cs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (excess f)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
      have cap : (∑ j ∈ B, excess f j)^2 ≤ (2048*C*(r:ℝ)^11)^2 := by
        apply cs.trans
        rw [show (2048*C*(r:ℝ)^11)^2 =
          (2*(r:ℝ))^4*(C^2*(2*(r:ℝ))^18) by ring]
        exact mul_le_mul card energy (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      nlinarith only [cap,show 0 ≤ 2048*C*(r:ℝ)^11 by positivity]
    calc
      _ ≤ ∑ j ∈ B, excess f j / (r:ℝ)^12 := by
        apply sum_le_sum
        intro j hj
        have ej : 0 ≤ excess f j := le_max_right _ _
        apply max_le _ (by positivity)
        unfold correction
        apply (div_le_div_iff₀ (pow_pos (width_pos j) _) (by positivity : (0:ℝ)<(r:ℝ)^12)).mpr
        have low : (r:ℝ)^4 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
        have cube : 4*(r:ℝ)^12 ≤ width j ^ 3 := by
          have ge : 2*(r:ℝ)^4 ≤ width j := by unfold width; linarith
          have a := pow_le_pow_left₀ (by positivity) ge 3
          linarith only [a,show (0:ℝ) ≤ (r:ℝ)^12 by positivity]
        have hm : moment f j ≤ excess f j := le_max_left _ _
        linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (r:ℝ)^12 by positivity),
          mul_le_mul_of_nonneg_left cube ej]
      _ ≤ _ := by
        rw [← sum_div,div_le_div_iff₀ (by positivity : (0:ℝ)<(r:ℝ)^12) rp]
        linarith only [mul_le_mul_of_nonneg_right total rp.le]
  have shell_total (f : ℕ → ℝ) (C : ℝ) (cp : 0 ≤ C) (h : control f C) (m : ℕ) :
      ∑ j ∈ Ico 1 ((2^m)^4), max (correction f j) 0 ≤ 4096*C - 4096*C/(2:ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
      have big := mean_shell f (2^m) C cp hp h
      rw [Nat.cast_pow, Nat.cast_ofNat] at big
      have low : 1 ≤ ((2:ℕ)^m)^4 := Nat.one_le_pow _ _ hp
      have ge : ((2:ℕ)^m)^4 ≤ (2*2^m)^4 := by gcongr; omega
      have eq : Ico 1 ((2*2^m)^4) =
          Ico 1 ((2^m)^4) ∪ Ico ((2^m)^4) ((2*2^m)^4) := by
        ext k; simp only [mem_Ico,mem_union]; omega
      have dis : Disjoint (Ico 1 ((2^m)^4)) (Ico ((2^m)^4) ((2*2^m)^4)) := by
        rw [Finset.disjoint_left]
        intro k hk ht
        exact (not_lt.mpr (mem_Ico.mp ht).1) (mem_Ico.mp hk).2
      rw [pow_succ' (2:ℕ),eq,sum_union dis,pow_succ (2:ℝ),← div_div]
      refine (_root_.add_le_add ih big).trans ?_
      apply le_of_eq
      ring
  have uniform_correction (f : ℕ → ℝ) (C : ℝ) (cp : 0 ≤ C) (h : control f C) (n : ℕ) :
      ∑ j ∈ Icc 1 n, correction f j ≤ 4096*C := by
    have nlt : n < ((2:ℕ)^n)^4 :=
      lt_of_lt_of_le Nat.lt_two_pow_self (le_self_pow₀ (Nat.one_le_pow _ _ (by decide)) (by decide))
    have sub : Icc 1 n ⊆ Ico 1 ((2^n)^4) := by
      intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
    have h₁ : (∑ j ∈ Icc 1 n, correction f j) ≤
        ∑ j ∈ Icc 1 n, max (correction f j) 0 := sum_le_sum (fun j _ => le_max_left _ _)
    have h₂ := sum_le_sum_of_subset_of_nonneg sub (f := fun j => max (correction f j) 0)
      (fun _ _ _ => le_max_right _ _)
    exact h₁.trans (h₂.trans ((shell_total f C cp h n).trans (sub_le_self _ (by positivity))))
  have from_mean (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1)
      (coarse : ∃ A : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ -A ≤ ∑ j ∈ Icc 1 n, mean f j)
      (order : ∃ C : ℝ, 0 ≤ C ∧ control f C) :
      ∃ D : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ -D ≤ runningSum f n := by
    obtain ⟨A,avg⟩ := coarse
    obtain ⟨C,cp,h⟩ := order
    refine ⟨2*A + 4096*C + 3, fun m => ?_⟩
    obtain ⟨n,mn,pos⟩ := avg m
    refine ⟨(n+1)^2,by nlinarith,?_⟩
    have e := (abs_le.mp (error_total f n hf)).1
    linarith only [e,pos,uniform_correction f C cp h n,
      show (0:ℝ) ≤ 3/((n:ℝ)+1) by positivity]
  exact from_mean x hx coarseBound momentBound

lemma cancel_window (u : ℕ → ℝ) (a b : ℕ) (le : a ≤ b) :
    (∑ k ∈ Ioc a b, (u (k-1) - u k)) = u a - u b := by
  induction b, le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have e : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext k; simp only [mem_insert, mem_Ioc]; omega
    rw [e, sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

lemma telescope (v : ℕ → ℝ) (a b : ℕ) (le : a ≤ b) :
    ∑ j ∈ Ico a b, (v (j+1) - v j) = v b - v a := by
  induction b,le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have e : Ico a (b+1) = insert b (Ico a b) := by
      ext k; simp only [mem_insert,mem_Ico]; omega
    rw [e,sum_insert (by simp),ih]; ring

lemma index_cap (m : ℕ) : Nat.nth Nat.Prime (4^m) ≤ 16*(m+1)*4^m := by
  let X := 16*(m+1)*4^m
  let U := 3*m+5
  have h4 : 1 ≤ 4^m := Nat.one_le_pow _ _ (by decide)
  have xp : 0 < X := by unfold X; positivity
  have l : X + 1 ≤ 2^U := by
    have lin : m+1 ≤ 2^m := Nat.lt_two_pow_self
    have e : 2^U = 32*(2^m)*4^m := by
      unfold U
      rw [show 3*m+5=5+m+2*m by omega,pow_add,pow_add,pow_mul]
      rfl
    rw [e]
    unfold X
    have u := Nat.mul_le_mul_right (4^m) (Nat.mul_le_mul_left 16 lin)
    have pos : 0 < 2^m*4^m := by positivity
    linarith only [u,pos]
  have big : (4^m + 1)*U < X := by
    unfold X U
    nlinarith [Nat.mul_le_mul_left m h4, Nat.zero_le (m*4^m)]
  by_contra! bad
  have c : primeCounting X ≤ 4^m := by
    have mon : Monotone (Nat.count Nat.Prime) := by
      apply monotone_nat_of_le_succ
      intro n
      rw [Nat.count_succ]; omega
    change Nat.count Nat.Prime (X+1) ≤ _
    have z := mon (show X+1 ≤ Nat.nth Nat.Prime (4^m) from bad)
    change primeCounting' (X+1) ≤ primeCounting' (Nat.nth Nat.Prime (4^m)) at z
    rw [Nat.primeCounting'_nth_eq] at z
    exact z
  have v := (Chebyshev.psi_ge X).trans (Chebyshev.psi_le_primeCounting_mul_log X)
  have up : Real.log ((X:ℝ)+1) ≤ (U:ℝ) * Real.log 2 := by
    have k : (X:ℝ)+1 ≤ (2:ℝ)^U := by exact_mod_cast l
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) k
  have part := (Real.log_le_log (show 0 < (X:ℝ) by positivity)
    (show (X:ℝ) ≤ X+1 by linarith)).trans up
  have cost : X ≤ (primeCounting X + 1)*U := by
    have z : (X:ℝ) ≤ ((primeCounting X:ℝ)+1)*U := by
      apply le_of_mul_le_mul_right _ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)
      linarith only [v,up,mul_le_mul_of_nonneg_left part
        (show (0:ℝ) ≤ primeCounting X by positivity)]
    exact_mod_cast z
  exact (Nat.not_le_of_lt big) (cost.trans (Nat.mul_le_mul_right _ (by omega)))


/- Turn the block counts into lower bounds for ordinary comparison means.
A pair with an intermediate prime cancels at both endpoints. Then only
neighboring pairs and a boundary correction remain. -/
set_option maxHeartbeats 4600000 in
lemma coarse_means (assumption₁ : H1) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ -B ≤ ∑ j ∈ Icc 1 n,
      (∑ k ∈ Ioc (j^2) ((j+1)^2),
        (((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ)) /
        (2*(j:ℝ)+1) := by
  let P (n : ℕ) := Nat.nth Nat.Prime n
  have monotoneP : StrictMono P :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have no_middle (n q : ℕ) (l : P n < q) (r : q < P (n+1)) :
      ¬Nat.Prime q := by
    intro prime
    have u : P (Nat.count Nat.Prime q) = q := Nat.nth_count prime
    rw [← u] at l r
    have a := monotoneP.lt_iff_lt.mp l
    have b := monotoneP.lt_iff_lt.mp r
    omega
  let isolated (x h : ℕ) : Prop :=
    ∀ j : ℕ, 0 < j → j < h → ¬Nat.Prime (x-j) ∧ ¬Nat.Prime (x+j)
  let signGap (k : ℕ) : ℝ :=
    (((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ)
  let flag (x h : ℕ) : ℝ := if isolated x h then 1 else 0
  have flag_range (x h : ℕ) : 0 ≤ flag x h ∧ flag x h ≤ 1 := by
    unfold flag; split <;> norm_num
  have empty_iff (n h : ℕ) :
      isolated (P (n+1)) h ↔
        h ≤ OeisA92243.primeGap (n+1) ∧ h ≤ OeisA92243.primeGap (n+2) := by
    have l := monotoneP (show n < n+1 by omega)
    have r := monotoneP (show n+1 < n+2 by omega)
    change _ ↔ h ≤ P (n+1)-P n ∧ h ≤ P (n+2)-P (n+1)
    constructor
    · intro u
      constructor
      · by_contra! a
        have b := (u (P (n+1) - P n) (by omega) a).1
        rw [show P (n+1) - (P (n+1) - P n) = P n by omega] at b
        exact b (Nat.prime_nth_prime _)
      · by_contra! a
        have b := (u (P (n+2)-P (n+1)) (by omega) a).2
        rw [show P (n+1) + (P (n+2)-P (n+1)) = P (n+2) by omega] at b
        exact b (Nat.prime_nth_prime _)
    · rintro ⟨a,b⟩ j hj jh
      have e : P (n+1+1)=P (n+2) := rfl
      exact ⟨no_middle n _ (by omega) (by omega),no_middle (n+1) _ (by omega) (by omega)⟩
  let signedPair (x h : ℕ) : ℝ :=
    if Nat.Prime (x-h) then flag x h - flag (x-h) h else 0
  have pair_exact (n h : ℕ) (hp : 0 < h) :
      signedPair (P (n+1)) h = if h = OeisA92243.primeGap (n+1) then
        flag (P (n+1)) h - flag (P n) h else 0 := by
    let x := P (n+1)
    let y := P n
    have gap : OeisA92243.primeGap (n+1) = x-y := rfl
    have xy : y < x := monotoneP (by omega : n<n+1)
    unfold signedPair
    rw [gap]
    change (if Nat.Prime (x-h) then flag x h - flag (x-h) h else 0) =
      if h=x-y then flag x h - flag y h else 0
    rcases lt_trichotomy h (x-y) with a|a|a
    · have no : ¬Nat.Prime (x-h) := no_middle n (x-h)
        (show y < x-h by omega) (show x-h < x by omega)
      rw [if_neg no, if_neg a.ne]
    · rw [if_pos a, show x-h=y by omega, if_pos (show Nat.Prime y from Nat.prime_nth_prime _)]
    · rw [if_neg a.ne']
      split
      next prime =>
        have lo := prime.two_le
        have mid : Nat.Prime y := Nat.prime_nth_prime _
        have nx : ¬isolated x h := by
          intro q
          have u := (q (x-y) (by omega) a).1
          rw [show x-(x-y)=y by omega] at u
          exact u mid
        have ny : ¬isolated (x-h) h := by
          intro q
          have v := (q (y-(x-h)) (by omega) (by omega)).2
          rw [show x-h+(y-(x-h))=y by omega] at v
          exact v mid
        unfold flag
        rw [if_neg nx,if_neg ny,sub_self]
      next => rfl
  let block (j : ℕ) : Finset ℕ := Ioc (j^2) ((j+1)^2)
  let width (j : ℕ) : ℝ := 2 * (j:ℝ) + 1
  have width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
  let mean (f : ℕ → ℝ) (j : ℕ) := (∑ k ∈ block j, f k) / width j
  let available (k : ℕ) := flag (P k) (OeisA92243.primeGap k)

  let oriented (k : ℕ) := available k - flag (P (k-1)) (OeisA92243.primeGap k)
  let tally (j : ℕ) := ∑ k ∈ block j, oriented k
  have all_pairs (k H : ℕ) (hk : 1 ≤ k) :
      ∑ h ∈ Icc 1 H, signedPair (P k) h =
        if OeisA92243.primeGap k ≤ H then oriented k else 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
    have l := monotoneP (show n<n+1 by omega)
    have positive : 1 ≤ OeisA92243.primeGap (n+1) := by
      change 1 ≤ P (n+1)-P n; omega
    split
    next bound =>
      rw [sum_eq_single_of_mem _ (mem_Icc.mpr ⟨positive,bound⟩)]
      · rw [pair_exact n _ positive,if_pos rfl]
        rfl
      · intro j hj jne
        rw [pair_exact n _ (mem_Icc.mp hj).1,if_neg jne]
    next bound =>
      apply sum_eq_zero
      intro j hj
      rw [mem_Icc] at hj
      rw [pair_exact n _ hj.1,if_neg (by omega)]
  have pair_bridge (k : ℕ) (hk : 2 ≤ k) :
      signGap k = oriented k + (available (k-1) - available k) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
    have eq : signGap (n+2) = available (n+1) -
        flag (P (n+1)) (OeisA92243.primeGap (n+2)) := by
      unfold signGap available flag
      rw [show n+2-1=n+1 by rfl]
      simp only [empty_iff,le_refl,true_and,and_true]
      rcases lt_trichotomy (OeisA92243.primeGap (n+1)) (OeisA92243.primeGap (n+2))
        with small|same|large
      · rw [Int.sign_eq_one_of_pos (by omega)]
        split_ifs <;> first | omega | norm_num
      · rw [same,sub_self,Int.sign_zero]
        split_ifs <;> first | omega | norm_num
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        split_ifs <;> first | omega | norm_num
    unfold oriented
    rw [eq,show n+2-1=n+1 by rfl]
    ring
  have bias (j : ℕ) (hj : 1 ≤ j) :
      mean signGap j = tally j / width j +
        (available (j^2) - available ((j+1)^2)) / width j := by
    have e : ∑ k ∈ block j, signGap k =
        ∑ k ∈ block j, (oriented k + (available (k-1)-available k)) := by
      apply sum_congr rfl
      intro k hk
      have l := (mem_Ioc.mp hk).1
      have q : 1 ≤ j^2 := Nat.one_le_pow _ _ hj
      exact pair_bridge k (by omega)
    unfold mean tally
    rw [e,sum_add_distrib,← add_div]
    simp only [block,cancel_window available (j^2) ((j+1)^2) (by gcongr; omega)]
  have bridge_total (n : ℕ) :
      (1-available ((n+1)^2)) / width n ≤
        (∑ j ∈ Icc 1 n, mean signGap j) - ∑ j ∈ Icc 1 n, tally j / width j := by
    induction n with
    | zero =>
      have a : available 1=1 := by
        have eq : OeisA92243.primeGap 1 = 1 := by
          change P 1 - P 0 = 1
          rw [show P 1=3 from Nat.nth_prime_one_eq_three,
            show P 0=2 from Nat.nth_prime_zero_eq_two]
        unfold available flag
        rw [eq,if_pos]
        intro t pos lt; omega
      simp [a]
    | succ n ih =>
      have less : (1-available ((n+1)^2)) / width (n+1) ≤
          (1-available ((n+1)^2)) / width n := by
        apply div_le_div_of_nonneg_left _ (width_pos n)
        · unfold width; push_cast; linarith
        · exact sub_nonneg.mpr (flag_range _ _).2
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1),
        bias (n+1) (by omega)]
      have same : (1-available ((n+1)^2)) / width (n+1) +
          (available ((n+1)^2) - available ((n+1+1)^2)) / width (n+1) =
          (1-available ((n+1+1)^2)) / width (n+1) := by rw [← add_div]; ring
      linarith only [less,ih,same]

  -- Dropping long pairs costs at most 256 in total. We charge the omitted
  -- contribution to a gap and sum the gap lengths before using Chebyshev.
  let scale (j : ℕ) := j * (Nat.log 2 j + 1)^3
  let shortCount (j : ℕ) := ∑ x ∈ (Ioc (P (j^2)) (P ((j+1)^2))).filter Nat.Prime,
    ∑ h ∈ Icc 1 (scale j), signedPair x h
  have short_index (j : ℕ) :
      shortCount j = ∑ k ∈ block j, ∑ h ∈ Icc 1 (scale j), signedPair (P k) h := by
    have eq : (Ioc (P (j^2)) (P ((j+1)^2))).filter Nat.Prime = (block j).image P := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,hp⟩ := mem_filter.mp hx
        have e : P (Nat.count Nat.Prime x) = x := Nat.nth_count hp
        refine mem_image.mpr ⟨_,?_,e⟩
        rw [← e, mem_Ioc] at a
        exact mem_Ioc.mpr ⟨monotoneP.lt_iff_lt.mp a.1,monotoneP.le_iff_le.mp a.2⟩
      · intro hx
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
        obtain ⟨a,b⟩ := mem_Ioc.mp hk
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨monotoneP a,monotoneP.monotone b⟩,
          Nat.prime_nth_prime _⟩
    unfold shortCount
    rw [eq, sum_image monotoneP.injective.injOn]

  have long_pair (k H : ℕ) (hk : 1 ≤ k) :
      (H:ℝ) * |(∑ h ∈ Icc 1 H, signedPair (P k) h) - oriented k| ≤
        (P k:ℝ) - P (k-1) := by
    have v : (P k:ℝ) - P (k-1) = OeisA92243.primeGap k := by
      rw [← Nat.cast_sub (monotoneP.monotone (Nat.sub_le k 1))]; rfl
    rw [v, all_pairs k H hk]
    split
    · rw [sub_self,abs_zero,mul_zero]; positivity
    · rw [zero_sub,abs_neg]
      have e := flag_range (P k) (OeisA92243.primeGap k)
      have f := flag_range (P (k-1)) (OeisA92243.primeGap k)
      refine (mul_le_of_le_one_right (Nat.cast_nonneg H) ?_).trans ?_
      · unfold oriented available
        rw [abs_le]; constructor <;> linarith
      · norm_cast; omega
  let loss (j : ℕ) := |shortCount j / width j - tally j / width j|
  have local_block_loss (m j : ℕ) (lo : 2^m ≤ j) :
      (2:ℝ)^m * ((2:ℝ)^m * ((m:ℝ)+1)^3) * loss j ≤
        (P ((j+1)^2):ℝ) - P (j^2) := by
    have cap : (2:ℝ)^m * ((m:ℝ)+1)^3 ≤ scale j := by
      have l : m ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) lo
      have v : 2^m * (m+1)^3 ≤ scale j := by unfold scale; gcongr
      exact_mod_cast v
    have len : (2:ℝ)^m ≤ width j := by
      have e : (2:ℝ)^m ≤ j := by exact_mod_cast lo
      unfold width; linarith
    have lhs : loss j = |shortCount j - tally j| / width j := by
      unfold loss
      rw [← sub_div,abs_div,abs_of_pos (width_pos j)]
    have comp : (2:ℝ)^m * ((2:ℝ)^m * ((m:ℝ)+1)^3) ≤ width j * (scale j:ℝ) :=
      mul_le_mul len cap (by positivity) (width_pos j).le
    rw [lhs]
    refine (mul_le_mul_of_nonneg_right comp (div_nonneg (abs_nonneg _) (width_pos j).le)).trans ?_
    rw [mul_comm (width j),mul_assoc,mul_div_cancel₀ _ (width_pos j).ne',
      short_index]
    unfold tally
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    have stop : (P ((j+1)^2):ℝ) - P (j^2) =
        ∑ k ∈ block j, ((P k:ℝ) - P (k-1)) := by
      have t := cancel_window (fun k => -(P k:ℝ)) (j^2) ((j+1)^2) (by gcongr; omega)
      simp only [neg_sub_neg] at t
      exact t.symm
    rw [stop]
    exact sum_le_sum (fun k hk => long_pair k (scale j) (by
      have a := (mem_Ioc.mp hk).1
      omega))
  have loss_shell (m : ℕ) :
      ∑ j ∈ Ico (2^m) (2^(m+1)), loss j ≤
        256/((m:ℝ)+1) - 256/((m:ℝ)+2) := by
    let A := (2:ℝ)^m * ((2:ℝ)^m * ((m:ℝ)+1)^3)
    have bound : A * (∑ j ∈ Ico (2^m) (2^(m+1)), loss j) ≤
        64*((m:ℝ)+2)*4^m := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ j ∈ Ico (2^m) (2^(m+1)), ((P ((j+1)^2):ℝ) - P (j^2)) :=
            sum_le_sum (fun j hj => local_block_loss m j (mem_Ico.mp hj).1)
        _ = (P ((2^(m+1))^2):ℝ) - P ((2^m)^2) :=
            telescope (fun n => (P (n^2):ℝ)) _ _ (by rw [pow_succ]; omega)
        _ ≤ _ := by
          have eq : (2^(m+1))^2 = (4:ℕ)^(m+1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
          rw [eq]
          have c : (P (4^(m+1)):ℝ) ≤ 16*((m:ℝ)+1+1)*4^(m+1) := by
            exact_mod_cast index_cap (m+1)
          rw [pow_succ (4:ℝ) m] at c
          linarith only [c, Nat.cast_nonneg (α := ℝ) (P ((2^m)^2))]
    have ap : 0 < A := by unfold A; positivity
    apply le_of_mul_le_mul_left _ ap
    refine bound.trans ?_
    have eq : A = (4:ℝ)^m * ((m:ℝ)+1)^3 := by
      unfold A
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [eq]
    have e : 256/((m:ℝ)+1) - 256/((m:ℝ)+2) = 256 / (((m:ℝ)+1)*((m:ℝ)+2)) := by
      field_simp; ring
    rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < ((m:ℝ)+1)*((m:ℝ)+2))]
    have v : ((m:ℝ)+2)^2 ≤ 4*((m:ℝ)+1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (4:ℝ)^m*((m:ℝ)+1) by positivity)]
  have loss_total (n : ℕ) : ∑ j ∈ Icc 1 n, loss j ≤ 256 := by
    have cap (m : ℕ) : ∑ j ∈ Ico 1 (2^m), loss j ≤ 256 - 256/((m:ℝ)+1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hp : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
        have ge : (2:ℕ)^m ≤ 2^(m+1) := by rw [pow_succ]; omega
        have eq : Ico 1 (2^(m+1)) = Ico 1 (2^m) ∪ Ico (2^m) (2^(m+1)) := by
          ext k; simp only [mem_Ico,mem_union]; omega
        have dis : Disjoint (Ico 1 (2^m)) (Ico (2^m) (2^(m+1))) := by
          rw [Finset.disjoint_left]
          intro k hk ht
          exact (not_lt.mpr (mem_Ico.mp ht).1) (mem_Ico.mp hk).2
        rw [eq,sum_union dis,Nat.cast_succ,show (m:ℝ)+1+1=m+2 by ring]
        linarith only [ih,loss_shell m]
    have sub : Icc 1 n ⊆ Ico 1 (2^n) := by
      intro k hk
      exact mem_Ico.mpr ⟨(mem_Icc.mp hk).1,lt_of_le_of_lt (mem_Icc.mp hk).2 Nat.lt_two_pow_self⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans ?_
    exact (cap n).trans (sub_le_self _ (by positivity))

  have coarse : ∃ A : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      -A ≤ ∑ j ∈ Icc 1 n, shortCount j / width j := assumption₁
  obtain ⟨A,hA⟩ := coarse
  change ∃ B : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ -B ≤ ∑ j ∈ Icc 1 n, mean signGap j
  refine ⟨A+256,fun m => ?_⟩
  obtain ⟨n,hn,low⟩ := hA m
  refine ⟨n,hn,?_⟩
  have e : (∑ j ∈ Icc 1 n, shortCount j / width j) -
      (∑ j ∈ Icc 1 n, tally j / width j) ≤ 256 := by
    rw [← sum_sub_distrib]
    exact le_trans (sum_le_sum (fun j _ => le_abs_self _)) (loss_total n)
  have v : 0 ≤ (1-available ((n+1)^2)) / width n :=
    div_nonneg (sub_nonneg.mpr (flag_range _ _).2) (width_pos n).le
  linarith only [bridge_total n,e,low,v]

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture4_R1_H2_R2.H1 := by
  intro h₁ h₂
  let s (k : ℕ) := (((OeisA92243.primeGap k:ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ)
  have hs (k : ℕ) : |s k| ≤ 1 := by
    unfold s
    rcases Int.sign_trichotomy ((OeisA92243.primeGap k:ℤ) -
      OeisA92243.primeGap (k-1)) with e|e|e <;> rw [e] <;> norm_num
  obtain ⟨D,hD⟩ := square_blocks s hs (coarse_means h₁) h₂
  refine ⟨D,fun m => ?_⟩
  obtain ⟨n,hn,low⟩ := hD m
  refine ⟨n,hn,?_⟩
  rw [show Icc 2 n = Ioc 1 n by ext k; simp only [mem_Icc,mem_Ioc]; omega]
  exact low

end OMA.R_OeisA92243_conjecture4_R1_H2_R2_H1_R1
