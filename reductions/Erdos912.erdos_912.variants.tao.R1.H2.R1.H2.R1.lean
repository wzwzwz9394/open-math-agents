import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1_H2_R1
import Mathlib

-- Reduction Erdos912.erdos_912.variants.tao.R1.H2.R1.H2.R1 of step Erdos912.erdos_912.variants.tao.R1.H2.R1.H2
-- Credit: @kumagi

/-!
# From prime tuple counts to the quotient occupancy discrepancy

Use Tao's intensity from https://www.erdosproblems.com/forum/thread/912.
For every fixed a > 0 retain all quotients k with k w > a, w = sqrt(log n/n).
On this entire tail the model intensity is bounded by 2/a². Its sum times
w tends to 2/a by telescoping. The order-one count is exactly a single
prime-count difference. The higher inputs count unordered tuples of primes
in the same quotient interval.

The truncation order is chosen after a, with no uniformity in the tuple
size required. Both remainder bounds follow from the model and the
fixed-order estimates themselves. Finally the omitted prefix costs at
most a after scaling. No independence or prime tuple estimate is asserted.
-/

namespace OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1_H2_R1

open Filter Finset
open scoped Topology

/-- Single primes in a moving interval. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ =>
    let w := Real.sqrt (Real.log n / n)
    let K := ⌊a / w⌋₊ + 1
    ((Nat.primeCounting (n / K) - Nat.primeCounting n.sqrt : ℕ) : ℝ) * w)
    atTop (𝓝 (2 / a))

/-- For each fixed tuple size, match the corresponding binomial moment. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ r : ℕ, 2 ≤ r → Tendsto (fun n : ℕ =>
    let w := Real.sqrt (Real.log n / n)
    let K := ⌊a / w⌋₊ + 1
    let P := (Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2
    (∑ k ∈ Icc K n, (((P.filter fun p => n / p = k).card.choose r : ℝ) -
      (2 / ((k : ℝ)*w)^2)^r / r.factorial)) * w) atTop (𝓝 0)

-- Credit: @wesleyfei1, following the moment method of Will Sawin (https://mathoverflow.net/a/413344).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c6b0976522f5b6fd4af8a813bf97f8af18adf66/reductions/Erdos912.erdos_912.R2.H2.R1.H2.R2.lean#L18-L35
lemma alternatingError (m k : ℕ) :
    (1 : ℝ) - ∑ r ∈ range k, (-1 : ℝ)^r * ((m+1).choose (r+1) : ℝ) =
      (-1 : ℝ)^k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, ← sub_sub, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

lemma binomialError (m k : ℕ) :
    |(if 0 < m then (1 : ℝ) else 0) -
      ∑ r ∈ range k, (-1 : ℝ)^r * (m.choose (r+1) : ℝ)| ≤ (m.choose (k+1) : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [if_pos (Nat.succ_pos _), alternatingError, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

lemma poisson_error (x C : ℝ) (hx : 0 ≤ x) (hc : x ≤ C) (j : ℕ) :
    |(1 - Real.exp (-x)) - ∑ r ∈ range j, (-1:ℝ)^r * (x^(r+1) / (r+1).factorial)| ≤
    x * ∑' i : ℕ, C^(i+j) / (i+j).factorial := by
  have h := (Real.summable_pow_div_factorial (-x)).sum_add_tsum_nat_add (j+1)
  rw [← show Real.exp (-x) = ∑' r : ℕ, (-x)^r / r.factorial by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at h
  rw [sum_range_succ'] at h
  have he : (∑ r ∈ range j, (-1:ℝ)^r * (x^(r+1) / (r+1).factorial)) =
      -∑ r ∈ range j, (-x)^(r+1) / (r+1).factorial := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    rw [neg_pow x, pow_succ (-1:ℝ)]
    ring
  rw [he,← h]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [show ∀ y z : ℝ, 1 - (y + 1 + z) - -y = -z by intros;ring, abs_neg,← tsum_mul_left]
  have hs := (summable_nat_add_iff j).2 (Real.summable_pow_div_factorial C)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hs.mul_left x).hasSum ?_
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg hx,Nat.abs_cast,
    ← Nat.add_assoc,pow_succ,mul_comm _ x,← mul_div_assoc]
  have hfac : (((i+j).factorial):ℝ) ≤ ((i+j+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : i+j ≤ i+j+1)
  exact div_le_div₀ (by have := hx.trans hc; positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hc _) hx)
    (by positivity) hfac

lemma telescope (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (w : ℝ) (hw : 0 < w) :
    let S := (∑ k ∈ Icc (m+1) n, 2 / ((k:ℝ)*w)^2) * w
    2 / (((m:ℝ)+1)*w) - 2 / (((n:ℝ)+1)*w) ≤ S ∧ S ≤ 2 / ((m:ℝ)*w) := by
  let f := fun k : ℕ => 2 / ((k:ℝ)*w)
  have he : (∑ k ∈ Icc (m+1) n, 2 / ((k:ℝ)*w)^2) * w =
      ∑ k ∈ Ico m n, 2 / (((k:ℝ)+1)*w)^2 * w := by
    rw [sum_mul,← Ico_succ_right_eq_Icc]
    simpa only [Order.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using
      (sum_Ico_add' (fun k : ℕ => 2 / ((k:ℝ)*w)^2 * w) m n 1).symm
  dsimp only
  rw [he]
  have sub (g : ℕ → ℝ) : ∑ k ∈ Ico m n, (g k - g (k+1)) = g m - g n := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -g k) hmn
  constructor
  · rw [show 2 / (((m:ℝ)+1)*w) - 2 / (((n:ℝ)+1)*w) = f (m+1) - f (n+1) by simp [f],
      ← sub (fun k => f (k+1))]
    apply sum_le_sum
    intro k hk
    simp only [f,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  · refine le_trans ?_ (sub_le_self (f m) (show 0 ≤ f n by unfold f; positivity))
    rw [← sub f]
    apply sum_le_sum
    intro k hk
    have hp := hm.trans_le (mem_Ico.mp hk).1
    simp only [f,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith

lemma weight_limits (w : ℕ → ℝ) (hw : ∀ n : ℕ, w n = Real.sqrt (Real.log n / n)) :
    Tendsto w atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (n:ℝ)*w n) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · have he := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp h).sqrt
    rw [show w = _ from funext hw]
    simpa only [Real.rpow_one,Real.sqrt_zero,Function.comp_def] using he
  · have he := Real.tendsto_sqrt_atTop.comp (h.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h))
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change Real.sqrt ((n:ℝ)*Real.log n) = _
    rw [hw,show (n:ℝ)*Real.log n = (n:ℝ)^2 * (Real.log n/n) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg n)]

lemma mass_limit (w : ℕ → ℝ) (hw : ∀ n : ℕ, w n = Real.sqrt (Real.log n / n))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc (⌊a/w n⌋₊+1) n, 2 / ((k:ℝ)*w n)^2) * w n)
      atTop (𝓝 (2/a)) := by
  let m := fun n : ℕ => ⌊a/w n⌋₊
  obtain ⟨hz,ht⟩ := weight_limits w hw
  have hw0 : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    rw [hw]
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos (by exact_mod_cast hn)) (by positivity))
  have hr : Tendsto (fun n => (m n:ℝ)*w n) atTop (𝓝 a) := by
    have h := (tendsto_const_nhds (x := a)).sub hz
    rw [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [hw0] with n hn
      have hh := (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one (a/w n))
      unfold m; linarith
    · filter_upwards [hw0] with n hn
      exact (le_div_iff₀ hn).mp (Nat.floor_le (by positivity))
  have hl : Tendsto (fun n => ((m n:ℝ)+1)*w n) atTop (𝓝 a) := by
    simpa only [add_mul,one_mul,add_zero] using hr.add hz
  have htop : Tendsto (fun n : ℕ => ((n:ℝ)+1)*w n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [hw0] with n hn
    simp only [add_mul,one_mul]
    exact le_add_of_nonneg_right hn.le
  have hb := ((tendsto_const_nhds (x := (2:ℝ))).div hl ha.ne').sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop htop)
  rw [sub_zero] at hb
  have he : ∀ᶠ n in atTop, 0 < m n ∧ m n ≤ n := by
    filter_upwards [hw0,hz.eventually (gt_mem_nhds ha),ht.eventually (eventually_ge_atTop a)]
      with n hn hs hf
    refine ⟨Nat.floor_pos.mpr ((one_le_div hn).mpr hs.le),?_⟩
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ a/w n)).trans ((div_le_iff₀ hn).mpr hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb
    ((tendsto_const_nhds (x := (2:ℝ))).div hr ha.ne') ?_ ?_
  · filter_upwards [he,hw0] with n h hn using (telescope _ _ h.1 h.2 _ hn).1
  · filter_upwards [he,hw0] with n h hn using (telescope _ _ h.1 h.2 _ hn).2

lemma count_first (n K : ℕ) (hk : 0 < K) :
    let P := (Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2
    (∑ k ∈ Icc K n, (P.filter fun p => n/p = k).card) =
      Nat.primeCounting (n/K) - Nat.primeCounting n.sqrt := by
  intro P
  rw [sum_card_fiberwise_eq_card_filter P _ (fun p => n/p)]
  have he : (P.filter fun p => n/p ∈ Icc K n) = (n/K).primesLE \ n.sqrt.primesLE := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    simp only [P,mem_filter,mem_Icc,sq,← Nat.sqrt_lt]
    constructor
    · rintro ⟨⟨⟨hp,_⟩,hpr,hs⟩,hK,_⟩
      exact ⟨⟨(Nat.le_div_iff_mul_le hk).mpr (by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hK),hpr⟩, fun h => hs.not_ge h.1⟩
    · rintro ⟨⟨hp,hpr⟩,hs⟩
      exact ⟨⟨⟨hpr.pos,hp.trans (Nat.div_le_self _ _)⟩,hpr,lt_of_not_ge fun h => hs ⟨h,hpr⟩⟩,
        (Nat.le_div_iff_mul_le hpr.pos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hp),
        Nat.div_le_self _ _⟩
  rw [he]
  rcases le_total n.sqrt (n/K) with h|h
  · rw [card_sdiff_of_subset (Nat.primesLE_mono h),Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h),card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]

lemma image_count (n : ℕ) :
    let P := (Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2
    ((P.image fun p => n/p).card : ℝ) =
      ∑ k ∈ Icc 1 n, if 0 < (P.filter fun p => n/p = k).card then (1:ℝ) else 0 := by
  intro P
  rw [sum_boole]
  have he : P.image (fun p => n/p) = (Icc 1 n).filter
      (fun k => 0 < (P.filter fun p => n/p = k).card) := by
    ext k
    simp only [mem_image,mem_filter,card_pos,Finset.Nonempty]
    constructor
    · rintro ⟨p,hp,rfl⟩
      have ht := mem_Icc.mp (mem_filter.mp hp).1
      exact ⟨mem_Icc.mpr ⟨Nat.div_pos ht.2 ht.1,Nat.div_le_self _ _⟩,p,hp,rfl⟩
    · exact fun h => h.2
  rw [he]

lemma local_error (x C : ℝ) (hx : 0 ≤ x) (hc : x ≤ C) (m j : ℕ) :
    let F := fun r : ℕ => (m.choose r : ℝ) - x^r / r.factorial
    |((if 0 < m then (1:ℝ) else 0) - (1 - Real.exp (-x))) -
      ∑ r ∈ range j, (-1:ℝ)^r * F (r+1)| ≤
      F (j+1) + (C^j/j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial) * x := by
  intro F
  have hp := poisson_error x C hx hc j
  have hb := binomialError m j
  have hu : x^(j+1) / ((j+1).factorial:ℝ) ≤ C^j / j.factorial * x := by
    have hc0 := hx.trans hc
    rw [pow_succ,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hc j) hx)
      (by positivity) (by exact_mod_cast Nat.factorial_le (by omega : j ≤ j+1))
  simp only [F,mul_sub,sum_sub_distrib]
  rw [abs_le] at hp hb ⊢
  constructor <;> linarith

lemma compare_window (S : Finset ℕ) (m : ℕ → ℕ) (x : ℕ → ℝ) (C w : ℝ)
    (hw : 0 ≤ w) (hx : ∀ k ∈ S, 0 ≤ x k ∧ x k ≤ C) (j : ℕ) :
    let F := fun r : ℕ => (∑ k ∈ S, (((m k).choose r : ℝ) - x k ^ r / r.factorial)) * w
    let D := (∑ k ∈ S, ((if 0 < m k then (1:ℝ) else 0) - (1 - Real.exp (-(x k))))) * w
    |D| ≤ |∑ r ∈ range j, (-1:ℝ)^r * F (r+1)| + F (j+1) +
      (C^j/j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial) * ((∑ k ∈ S, x k) * w) := by
  intro F D
  let f := fun r k : ℕ => ((m k).choose r : ℝ) - x k ^ r / r.factorial
  let d := fun k : ℕ => (if 0 < m k then (1:ℝ) else 0) - (1 - Real.exp (-(x k)))
  let E := C^j/j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial
  let A := ∑ r ∈ range j, (-1:ℝ)^r * F (r+1)
  have he : A = (∑ k ∈ S, ∑ r ∈ range j, (-1:ℝ)^r * f (r+1) k) * w := by
    unfold A F f
    rw [sum_comm (s := S),sum_mul]
    apply sum_congr rfl
    intro r _
    rw [← mul_sum,mul_assoc]
  have h : |D-A| ≤ F (j+1) + E * ((∑ k ∈ S, x k) * w) := by
    rw [he]
    change |(∑ k ∈ S, d k) * w - _| ≤ (∑ k ∈ S, f (j+1) k)*w + _
    rw [← mul_assoc E,← add_mul,← sub_mul,abs_mul,abs_of_nonneg hw,
      ← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hw
    exact sum_le_sum fun k hk => local_error _ _ (hx k hk).1 (hx k hk).2 _ _
  change |D| ≤ |A| + F (j+1) + E * _
  linarith only [h,abs_sub_abs_le_abs_sub D A]

lemma window_limit (S : ℕ → Finset ℕ) (m : ℕ → ℕ → ℕ) (x : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (B C : ℝ) (hw : ∀ᶠ n in atTop, 0 ≤ w n)
    (hx : ∀ᶠ n in atTop, ∀ k ∈ S n, 0 ≤ x n k ∧ x n k ≤ C)
    (hmass : Tendsto (fun n => (∑ k ∈ S n, x n k) * w n) atTop (𝓝 B))
    (hm : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n =>
      (∑ k ∈ S n, (((m n k).choose r : ℝ) - x n k ^ r / r.factorial)) * w n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ S n, ((if 0 < m n k then (1:ℝ) else 0) -
      (1 - Real.exp (-(x n k))))) * w n) atTop (𝓝 0) := by
  let F := fun r n : ℕ => (∑ k ∈ S n, (((m n k).choose r : ℝ) - x n k ^ r / r.factorial)) * w n
  let E := fun j : ℕ => C^j/j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial
  have hlim : Tendsto (fun j => E j * B) atTop (𝓝 0) := by
    have h := ((Real.summable_pow_div_factorial C).tendsto_atTop_zero.add
      (tendsto_sum_nat_add (fun j => C^j / j.factorial))).mul_const B
    simpa only [zero_add,zero_mul] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hA : Tendsto (fun n => ∑ r ∈ range j, (-1:ℝ)^r * F (r+1) n) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f := fun r n => (-1:ℝ)^r * F (r+1) n)
      (a := fun _ => (0:ℝ)) (range j) (fun r _ => by
        simpa only [mul_zero] using (hm (r+1) (by omega)).const_mul ((-1:ℝ)^r))
    simpa using h
  have he := (hA.abs.add (hm (j+1) (by omega))).add (hmass.const_mul (E j))
  rw [abs_zero,zero_add,zero_add] at he
  filter_upwards [hw,hx,he.eventually (gt_mem_nhds hj)] with n hn hxn hen
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (compare_window (S n) (m n) (x n) _ _ hn hxn j) hen

lemma discard (n m : ℕ) (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1) :
    |(∑ k ∈ Icc 1 n, d k) - (∑ k ∈ Icc (m+1) n, d k)| ≤ (m:ℝ) := by
  have h : Icc (m+1) n ⊆ Icc 1 n := Icc_subset_Icc_left (Nat.succ_pos _)
  have hs : Icc 1 n \ Icc (m+1) n ⊆ Icc 1 m := by
    intro k hk
    have hh := Finset.mem_sdiff.mp hk
    simp only [mem_Icc] at hh ⊢
    omega
  rw [← sum_sdiff_eq_sub h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hd k).trans ?_)
  have hc := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  simpa using (Nat.cast_le (α := ℝ)).mpr hc

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H2
  let w := fun n : ℕ => Real.sqrt (Real.log n / n)
  let x := fun n k : ℕ => 2 / ((k:ℝ)*w n)^2
  let P := fun n : ℕ => (Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2
  let m := fun n k : ℕ => ((P n).filter fun p => n/p=k).card
  let d := fun n k : ℕ => (if 0 < m n k then (1:ℝ) else 0) - (1 - Real.exp (-(x n k)))
  have hd (n k : ℕ) : |d n k| ≤ 1 := by
    have hx : 0 ≤ x n k := by unfold x; positivity
    have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hp := Real.exp_pos (-(x n k))
    unfold d
    rw [abs_le]
    split <;> constructor <;> linarith
  have he (n : ℕ) : (((P n).image fun p => n/p).card : ℝ) * w n -
      (∑ k ∈ Icc 1 n, (1 - Real.exp (-2 / ((k:ℝ)*w n)^2)))*w n =
        (∑ k ∈ Icc 1 n, d n k)*w n := by
    have hi : (((P n).image fun p => n/p).card:ℝ) =
        ∑ k ∈ Icc 1 n, if 0 < m n k then (1:ℝ) else 0 := image_count n
    rw [hi,← sub_mul,← sum_sub_distrib]
    simp only [d,x,neg_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  let K := fun n => ⌊a/w n⌋₊+1
  let S := fun n : ℕ => Icc (K n) n
  have hm : Tendsto (fun n => (∑ k ∈ S n, x n k)*w n) atTop (𝓝 (2/a)) :=
    mass_limit w (fun _ => rfl) a ha
  have hw : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos (by exact_mod_cast hn)) (by positivity))
  have hwin : Tendsto (fun n => (∑ k ∈ S n, d n k)*w n) atTop (𝓝 0) := by
    refine window_limit S m x w (2/a) (2/a^2) (hw.mono fun _ hn => hn.le) ?_ hm ?_
    · filter_upwards [hw] with n hn
      intro k hk
      have h0 : a < (k:ℝ)*w n :=
        (div_lt_iff₀ hn).mp ((Nat.floor_lt (by positivity)).mp (mem_Icc.mp hk).1)
      unfold x
      exact ⟨by positivity,div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ ha.le h0.le 2)⟩
    · intro r hr
      by_cases h : r = 1
      · subst r
        have h := (h₁ a ha).sub hm
        rw [sub_self] at h
        refine h.congr fun n => ?_
        simp only [Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,
          div_one,sum_sub_distrib,← Nat.cast_sum]
        have hc : (∑ k ∈ S n, m n k) =
            Nat.primeCounting (n / K n) - Nat.primeCounting n.sqrt :=
          count_first n (K n) (Nat.succ_pos _)
        rw [hc,sub_mul]
      · exact h₂ a ha r (by omega)
  filter_upwards [hw,Metric.tendsto_nhds.mp hwin a ha] with n hn hsmall
  rw [Real.dist_eq,sub_zero] at hsmall ⊢
  rw [he n]
  have hb : |(∑ k ∈ Icc 1 n, d n k)*w n - (∑ k ∈ S n, d n k)*w n| ≤ a := by
    rw [← sub_mul,abs_mul,abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_right (discard n ⌊a/w n⌋₊ (d n) (hd n)) hn.le).trans
      ((le_div_iff₀ hn).mp (Nat.floor_le (by positivity)))
  rw [abs_le] at hb
  rw [abs_lt] at hsmall ⊢
  unfold a at hb hsmall
  constructor <;> linarith

end OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1_H2_R1
