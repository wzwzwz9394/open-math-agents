import OMAReductions.R_CramerConjecture_cramer_conjecture_R2_H2_R1
import Mathlib

-- Credit: @kumagi

/-!
# Cramér via sampling low-energy signals at primes

Work on the path 0,...,2^k with a Dirichlet condition on the right. A single
global estimate on the cone of signals with small Rayleigh quotient suffices.
There is no prime count or translation parameter in the estimate. The converse
below proves the k⁴ energy scale suffices in both directions with a k² sample weight.

The general graph sampling perspective is related to arXiv:1108.5637.
All finite path estimates used here are proved directly.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R2

open Finset

/-- A localized trial vector with explicit norm and Dirichlet energy bounds. -/
def H1 : Prop :=
  ∀ x w N : ℕ, x + 3 * w ≤ N → ∃ f : ℕ → ℝ,
    (∀ i, i ≤ x ∨ x + 3 * w ≤ i → f i = 0) ∧
    (w : ℝ) ^ 3 ≤ (∑ i ∈ range N, f i ^ 2) ∧
    (∑ i ∈ range N, (f (i+1) - f i) ^ 2) ≤ 3 * (w : ℝ)

/-- Open. Low energy forces a fraction of order at least 1/k² of mass on prime samples. -/
def H2 : Prop :=
  ∃ B K : ℕ, ∀ k : ℕ, K ≤ k → ∀ f : ℕ → ℝ, (∀ i, 2 ^ k ≤ i → f i = 0) →
    (B : ℝ) * (k : ℝ) ^ 4 * (∑ i ∈ range (2 ^ k), (f (i+1) - f i) ^ 2) ≤
      (∑ i ∈ range (2 ^ k), f i ^ 2) →
    (∑ i ∈ range (2 ^ k), f i ^ 2) ≤
      (B : ℝ) * (k : ℝ) ^ 2 * ∑ i ∈ range (2 ^ k) with i.Prime, f i ^ 2

/-- Each index occurs at most D times in the moving sums. -/
lemma moving_sum (D N : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ i, N ≤ i → g i = 0) :
    (∑ i ∈ range N, ∑ t ∈ range D, g (i+t)) ≤ (D : ℝ) * ∑ i ∈ range N, g i := by
  rw [sum_comm]
  have shift (t : ℕ) : (∑ i ∈ range N, g (i+t)) ≤ ∑ i ∈ range N, g i := by
    have eq : (∑ i ∈ range (t+N), g i) = ∑ i ∈ range N, g i := by
      rw [add_comm t, sum_range_add]
      simp [hz]
    rw [sum_range_add] at eq
    simp_rw [add_comm _ t]
    linarith [show 0 ≤ ∑ i ∈ range t, g i from sum_nonneg fun i _ => hg i]
  simpa [nsmul_eq_mul] using sum_le_sum (s := range D) fun t _ => shift t

lemma trace_bound (f : ℕ → ℝ) (i d D : ℕ) (hd : d < D) :
    (f (i+d) - f i) ^ 2 ≤ (D : ℝ) * ∑ t ∈ range D, (f (i+t+1) - f (i+t)) ^ 2 := by
  let h (t : ℕ) := f (i+t)
  have cs := sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1 : ℝ)) (fun t => h (t+1) - h t)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    sum_range_sub] at cs
  have e := sum_le_sum_of_subset_of_nonneg (f := fun t => (h (t+1) - h t) ^ 2)
    (range_mono hd.le) (fun _ _ _ => sq_nonneg _)
  have b := cs.trans (mul_le_mul (Nat.cast_le.mpr hd.le) e
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  simpa [h, ← add_assoc] using b

/-- A quantitative sampling inequality for arbitrary D-dense marks on a path. -/
lemma path_sampling (P : ℕ → Prop) [DecidablePred P] (D N : ℕ)
    (cover : ∀ i : ℕ, i < N → ∃ d < D, P (i+d))
    (f : ℕ → ℝ) (hz : ∀ i, N ≤ i → f i = 0) :
    (∑ i ∈ range N, f i ^ 2) ≤
      2 * (D : ℝ) ^ 2 * (∑ i ∈ range N, (f (i+1) - f i) ^ 2) +
      2 * (D : ℝ) * ∑ i ∈ range N with P i, f i ^ 2 := by
  let E (i : ℕ) := (f (i+1) - f i) ^ 2
  let S (i : ℕ) := if P i then f i ^ 2 else 0
  have hS (i) : 0 ≤ S i := by unfold S; split <;> positivity
  have e := moving_sum D N E (fun _ => sq_nonneg _) (by
    intro i hi
    simp [E, hz i hi, hz (i+1) (by omega)])
  have s := moving_sum D N S hS (by intro i hi; simp [S, hz i hi])
  rw [sum_filter]
  calc
    _ ≤ ∑ i ∈ range N, (2 * (D : ℝ) * (∑ t ∈ range D, E (i+t)) +
        2 * ∑ t ∈ range D, S (i+t)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨d, hd, hp⟩ := cover i (mem_range.mp hi)
      have hs : f (i+d) ^ 2 ≤ ∑ t ∈ range D, S (i+t) := by
        have a := single_le_sum (f := fun t => S (i+t)) (fun t _ => hS _) (mem_range.mpr hd)
        rwa [show S (i+d) = f (i+d) ^ 2 by simp [S, hp]] at a
      have he : (f (i+d) - f i) ^ 2 ≤ (D : ℝ) * ∑ t ∈ range D, E (i+t) :=
        trace_bound f i d D hd
      linarith [sq_nonneg (2 * f (i+d) - f i)]
    _ ≤ 2 * (D : ℝ) ^ 2 * (∑ i ∈ range N, E i) + 2 * (D : ℝ) * ∑ i ∈ range N, S i := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) D)]

/-- The initial segment below the first controlled block costs only a fixed constant. -/
lemma prefix_cover (h : OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H2) :
    ∃ A K : ℕ, 1 ≤ A ∧ ∀ k ≥ K, ∀ i < 2 ^ k, ∃ d < A * k ^ 2, Nat.Prime (i+d) := by
  obtain ⟨C, L, hC⟩ := h
  refine ⟨2 ^ L + C + 1, L + 1, Nat.succ_pos _, ?_⟩
  intro k hk i hi
  let y := max i (2 ^ L)
  have hy : 2 ^ L ≤ y := le_max_right _ _
  have hy' : y ≤ 2 ^ k :=
    max_le hi.le (Nat.pow_le_pow_right (by decide) (by omega))
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hy)
  have hL := Nat.log_mono_right (b := 2) hy
  have hK := Nat.log_mono_right (b := 2) hy'
  rw [Nat.log_pow (by decide)] at hL hK
  obtain ⟨p, hp, hlt, hle⟩ := hC _ hL y (Nat.pow_log_le_self 2 hy0)
    (Nat.lt_pow_succ_log_self (by decide) _)
  have iy : i ≤ y := le_max_left _ _
  refine ⟨p - i, ?_, by rwa [Nat.add_sub_of_le (iy.trans hlt.le)]⟩
  have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hK 2)
  have a := Nat.mul_le_mul_left (2 ^ L) hk1
  rw [add_mul, add_mul, one_mul]
  unfold y at *
  omega

/-- Necessity, with a quantitative margin to absorb the difference energy. -/
theorem sampling_of_windows (h : OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H2) : H2 := by
  obtain ⟨A, K, hA, hcov⟩ := prefix_cover h
  refine ⟨4 * A ^ 2, K, ?_⟩
  intro k hk f hz hlow
  have h := path_sampling Nat.Prime _ _ (hcov k hk) f hz
  push_cast at h hlow ⊢
  have ha : (A : ℝ) ≤ (A : ℝ) ^ 2 := by
    have h1 : 1 ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have es := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (k : ℝ) ^ 2 * ∑ i ∈ range (2 ^ k) with i.Prime, f i ^ 2 by positivity)
  linarith

theorem trial_vector : H1 := by
  intro x w N hN
  let g (i : ℕ) := min (i - x) (x + 3 * w - i)
  let f (i : ℕ) : ℝ := g i
  have hz (i : ℕ) (h : i ≤ x ∨ x + 3 * w ≤ i) : f i = 0 := by
    have : g i = 0 := by unfold g; omega
    simp [f, this]
  refine ⟨f, hz, ?_, ?_⟩
  · calc
      (w : ℝ) ^ 3 = ∑ _i ∈ Ico (x+w) (x+2*w), (w : ℝ) ^ 2 := by
        rw [sum_const, Nat.card_Ico, show x + 2*w - (x+w) = w by omega, nsmul_eq_mul]
        ring
      _ ≤ ∑ i ∈ Ico (x+w) (x+2*w), f i ^ 2 := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_Ico.mp hi
        have h : w ≤ g i := by unfold g; omega
        exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) 2
      _ ≤ ∑ i ∈ range N, f i ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
        intro i hi
        have := mem_Ico.mp hi
        exact mem_range.mpr (by omega)
  · have sub : Ico x (x+3*w) ⊆ range N := by
      intro i hi
      exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hN)
    rw [← sum_subset sub (f := fun i => (f (i+1) - f i) ^ 2) (by
      intro i _ hi
      simp only [mem_Ico] at hi
      rw [hz i (by omega), hz (i+1) (by omega)]
      norm_num)]
    calc
      _ ≤ ∑ _i ∈ Ico x (x+3*w), (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have a : g i ≤ g (i+1) + 1 := by unfold g; omega
        have b : g (i+1) ≤ g i + 1 := by unfold g; omega
        have u : f i ≤ f (i+1) + 1 := by unfold f; exact_mod_cast a
        have v : f (i+1) ≤ f i + 1 := by unfold f; exact_mod_cast b
        nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
      _ = 3 * (w : ℝ) := by simp [Nat.card_Ico]

lemma cube_le_exp (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]

lemma trial_scale (B n w : ℕ) (hw : w = 2 * (B+1) * n ^ 2) :
    (B : ℝ) * (n : ℝ) ^ 4 * (3 * (w : ℝ)) ≤ (w : ℝ) ^ 3 := by
  have hb : 3 * (B : ℝ) ≤ (2 * ((B : ℝ)+1)) ^ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n : ℝ) ^ 4 by positivity)
  have h' : 3 * (B : ℝ) * (n : ℝ) ^ 4 ≤ (w : ℝ) ^ 2 := by
    rw [hw]
    push_cast
    linarith
  linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) w)]

/-- Test the global estimate at level k+2, so even the last x in block k
has room for the entire trial vector on its right. -/
theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H2 := by
  intro trial sample
  obtain ⟨B, K, hB⟩ := sample
  let C := 24 * (B+1)
  refine ⟨C, K + C + 10, ?_⟩
  intro k hk x _ hx
  let w := 2 * (B+1) * (k+2) ^ 2
  have hpos : 0 < w := by unfold w; positivity
  have hw : 3*w ≤ C * k ^ 2 := by
    have h2 : (k+2)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) _
    unfold C w
    nlinarith [Nat.mul_le_mul_left (6 * (B+1)) h2]
  have hC : C * k ^ 2 ≤ 2 ^ k := by
    apply le_trans _ (cube_le_exp k (by omega))
    rw [show k ^ 3 = k * k ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hN : x + 3*w ≤ 2 ^ (k+2) := by
    rw [pow_succ] at hx
    rw [pow_succ, pow_succ]
    omega
  obtain ⟨f, supp, mass, energy⟩ := trial x w _ hN
  have hz (i) (hi : 2 ^ (k+2) ≤ i) : f i = 0 := supp i (.inr (hN.trans hi))
  have hlow := (mul_le_mul_of_nonneg_left energy
    (show 0 ≤ (B : ℝ) * ((↑(k+2 : ℕ)) : ℝ) ^ 4 by positivity)).trans
      ((trial_scale B (k+2) w rfl).trans mass)
  have hs := hB (k+2) (by omega) f hz hlow
  by_contra! h
  have empty : (∑ i ∈ range (2 ^ (k+2)) with i.Prime, f i ^ 2) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hp := (mem_filter.mp hi).2
    have hfi : f i = 0 := supp i (by
      by_cases hxi : x < i
      · have := h i hp hxi
        omega
      · omega)
    simp [hfi]
  rw [empty, mul_zero] at hs
  exact (not_lt_of_ge (mass.trans hs)) (by positivity)

theorem sampling_iff_windows : H2 ↔ OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H2 :=
  ⟨main trial_vector, sampling_of_windows⟩

end OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R2
