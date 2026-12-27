import OMAReductions.R_OeisA92243_conjecture4_R1

-- Reduction OeisA92243.conjecture4.R1.H2.R2 of step OeisA92243.conjecture4.R1.H2
-- Credit: @MonMothma1ABY

/-!
## Recovering the sign from weighted comparisons and local fluctuations

The first condition uses one signed comparison per term. The second only
sees the magnitude of the discrepancy on each interval (k, 4k]. Neither
requires locating a positive prefix. For arbitrary comparison sequences,
alternating −1 and +1 from index two gives the first condition alone.
Taking −1 at squares and zero elsewhere gives the second alone.

If every sufficiently late prefix is nonpositive, summation by parts
turns the first condition into summability of the absolute prefix scores
with weight k^(-3/2). Dilation by four preserves this summability, which
rules out the second condition.
-/

namespace OMA.R_OeisA92243_conjecture4_R1_H2_R2

open Nat
open Finset OeisA92243

/-- The running sum of comparisons weighted by the reciprocal square root
of the index does not tend to negative infinity. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
    -C ≤ ∑ k ∈ Icc 2 n,
      (((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ) / Real.sqrt k

/-- Divergence of the weighted absolute discrepancies inside moving windows.
This is invariant under reversing all comparison signs. -/
def H2 : Prop :=
  ∀ C : ℝ, ∃ n : ℕ,
    C < ∑ k ∈ Icc 2 n, |∑ t ∈ Icc (k+1) (4*k),
      (((OeisA92243.primeGap t : ℤ) - OeisA92243.primeGap (t-1)).sign : ℝ)| / ((k:ℝ) * Real.sqrt k)

lemma weight_drop (x : ℝ) (hx : 1 ≤ x) :
    1 / (x * Real.sqrt x) ≤ 4 * (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) := by
  have xp : 0 < x := by linarith
  have s := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have d := sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.2 xp) s)
  have bound : Real.sqrt (x+1) * (Real.sqrt (x+1) + Real.sqrt x) ≤ 4*x := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x+1), Real.sqrt_nonneg (x+1)]
  apply (div_le_iff₀ (by positivity : 0 < x * Real.sqrt x)).2
  calc
    1 = (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) * Real.sqrt x *
        (Real.sqrt (x+1) * (Real.sqrt (x+1) + Real.sqrt x)) := by
          field_simp
          nlinarith [Real.sq_sqrt xp.le, Real.sq_sqrt (by linarith : 0 ≤ x+1)]
    _ ≤ (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) * Real.sqrt x * (4*x) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

lemma comparison_step (n : ℕ) (hn : 1 ≤ n) :
    (a (n+1) : ℝ) = (a n : ℝ) + (((OeisA92243.primeGap (n+1) : ℤ) - OeisA92243.primeGap (n+1-1)).sign : ℝ) := by
  have h : a n = ∑ i ∈ Icc 2 n, ((OeisA92243.primeGap i:ℤ) - OeisA92243.primeGap (i-1)).sign := by
    by_cases l : n ≤ 1
    · rw [a, if_pos l, Finset.Icc_eq_empty_of_lt (by omega : n < 2), sum_empty]
    · rw [a, if_neg l]
  rw [a, if_neg (by omega), h, sum_Icc_succ_top (by omega : 2 ≤ n+1), Int.cast_add]

lemma comparison_window (k n : ℕ) (hk : 1 ≤ k) (h : k ≤ n) :
    (∑ t ∈ Icc (k+1) n, (((OeisA92243.primeGap t : ℤ) - OeisA92243.primeGap (t-1)).sign : ℝ)) =
      (a n : ℝ) - a k := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Icc_succ_top (by omega : k+1 ≤ n+1), ih, comparison_step n (by omega)]
    ring

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture4_R1.H2 := by
  rintro ⟨C, lower⟩ windows M hM
  by_contra! h
  have neg (n : ℕ) (hn : M < n) : (a n : ℝ) ≤ 0 := by exact_mod_cast h n hn
  let D (k : ℕ) := (((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k-1)).sign : ℝ) / Real.sqrt k
  let B (k : ℕ) := |(a k : ℝ)| / ((k:ℝ) * Real.sqrt k)
  let E (n : ℕ) := (a n : ℝ) / Real.sqrt ((n:ℝ)+1)
  let T (n : ℕ) := 4 * (∑ k ∈ Icc 2 n, D k) + (∑ k ∈ Icc 2 n, B k) - 4 * E n
  have bn (k : ℕ) : 0 ≤ B k := by unfold B; positivity
  -- A nonpositive tail pays for its weighted absolute mass by summation by parts.
  have drops (n : ℕ) (hn : M ≤ n) : T (n+1) ≤ T n := by
    have v := neg (n+1) (by omega)
    have drop := mul_le_mul_of_nonneg_left (weight_drop ((n+1:ℕ):ℝ) (by norm_cast; omega))
      (neg_nonneg.mpr v)
    rw [Nat.cast_succ] at drop
    unfold T
    rw [sum_Icc_succ_top (by omega : 2 ≤ n+1), sum_Icc_succ_top (by omega : 2 ≤ n+1)]
    unfold B E D
    rw [abs_of_nonpos v, Nat.cast_succ]
    have recStep := comparison_step n (by omega)
    rw [recStep] at drop ⊢
    simp only [div_eq_mul_inv] at drop ⊢
    linarith only [drop]
  have bound (n : ℕ) (hn : M ≤ n) : T n ≤ T M := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (drops n hn).trans ih
  have cap (m : ℕ) : ∑ k ∈ Icc 2 m, B k ≤ T M + 4*C := by
    obtain ⟨n, hn, lo⟩ := lower (max (M+1) m)
    have hi := bound n (by omega)
    have en : E n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg n (by omega)) (by positivity)
    change -C ≤ ∑ k ∈ Icc 2 n, D k at lo
    change 4 * (∑ k ∈ Icc 2 n, D k) + (∑ k ∈ Icc 2 n, B k) - 4 * E n ≤ T M at hi
    have sub : Icc 2 m ⊆ Icc 2 n := by
      intro k hk
      rw [mem_Icc] at hk ⊢; omega
    have sm := sum_le_sum_of_subset_of_nonneg sub (f := B) (fun k _ _ => bn k)
    linarith only [sm, lo, hi, en]

  -- Dilating k to 4k costs a factor of eight in the weight.
  have dilation (k : ℕ) :
      |(a (4*k) : ℝ)| / ((k:ℝ) * Real.sqrt k) = 8 * B (4*k) := by
    unfold B
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
    ring
  obtain ⟨m, hm⟩ := windows (9 * (T M + 4*C))
  have sub : (Icc 2 m).image (fun k => 4*k) ⊆ Icc 2 (4*m) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    rw [mem_Icc] at hk ⊢; omega
  have other : ∑ k ∈ Icc 2 m, B (4*k) ≤ T M + 4*C := by
    have v := sum_le_sum_of_subset_of_nonneg sub (f := B) (fun k _ _ => bn k)
    rw [sum_image (by intro x _ y _ he; dsimp at he; omega)] at v
    exact v.trans (cap (4*m))
  refine (not_lt_of_ge ?_) hm
  calc
    _ ≤ ∑ k ∈ Icc 2 m, (8 * B (4*k) + B k) := by
      apply sum_le_sum
      intro k hk
      have km := mem_Icc.mp hk
      rw [comparison_window k (4*k) (by omega) (by omega), ← dilation]
      unfold B
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
    _ ≤ 9 * (T M + 4*C) := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [other, cap m]

end OMA.R_OeisA92243_conjecture4_R1_H2_R2
