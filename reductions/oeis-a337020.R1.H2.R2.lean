import OMAReductions.R_oeis_a337020_R1
import Mathlib.Analysis.Real.Pi.Bounds

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A337020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175519
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383396

/-!
# Integer column tests for discs of unit area

After normalizing by the diameter, the side available to the centres is
sqrt(n*pi)/2 - 1. Use the certified 20-place upper bound for pi to choose
a grid, and sort only by vertical position. The horizontal cell word can
be reflected and translated to use cell zero and start in the near half.
A weighted forward path reaching the full height is an obstruction.

The three families of finite-word tests are outstanding. The middle one
isolates the closest numerical threshold, 45 discs at area 57.
-/
namespace OMA.R_oeis_a337020_R1_H2_R2
open OMA.S_oeis_a337020

/-- Reflect the grid, then translate it to have minimum zero.
The first entry is in the near half and every difference is preserved. -/
private lemma orient {K D : ℕ} (u : Fin (K+1) → Fin D) :
    ∃ x : Fin (K+1) → Fin D,
      (∃ i, (x i).val = 0) ∧ 2*(x 0).val < D ∧
      ∀ i j, (x i).val - (x j).val + ((x j).val - (x i).val) =
        (u i).val - (u j).val + ((u j).val - (u i).val) := by
  let g (i) := if 2*(u 0).val < D then (u i).val else D-1-(u i).val
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have low (i) := ha i (Finset.mem_univ i)
  have high (i) : g i < D := by unfold g; split <;> omega
  refine ⟨(fun i => ⟨g i - g a, by have := high i; omega⟩),⟨a,Nat.sub_self _⟩,?_,?_⟩
  · have h : 2*g 0 < D := by unfold g; split <;> omega
    change 2*(g 0 - g a) < D
    omega
  intro i j
  have hi := low i
  have hj := low j
  dsimp only
  unfold g at *
  split_ifs at * <;> omega

/-- Half-open columns of width 1/M, applied to coordinates scaled by M. -/
private lemma rounding (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u-v)^2 < (↑(⌊u⌋₊ - ⌊v⌋₊ + (⌊v⌋₊ - ⌊u⌋₊)) + (1 : ℝ))^2 := by
  have hp := Nat.floor_le hu
  have hq := Nat.floor_le hv
  have hp' := Nat.lt_floor_add_one u
  have hq' := Nat.lt_floor_add_one v
  rcases le_total ⌊u⌋₊ ⌊v⌋₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    have hh : (⌊u⌋₊ : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast h
    apply sq_lt_sq.mpr
    rw [abs_of_pos (by linarith : 0 < (⌊v⌋₊ : ℝ) - ⌊u⌋₊ + 1), abs_lt]
    constructor <;> linarith
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  have hh : (⌊v⌋₊ : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h
  apply sq_lt_sq.mpr
  rw [abs_of_pos (by linarith : 0 < (⌊u⌋₊ : ℝ) - ⌊v⌋₊ + 1), abs_lt]
  constructor <;> linarith


private lemma room (n M D : ℕ) (hm : 0 < M)
    (hd : 314159265358979323847 * n * M^2 < 4 * (M+D)^2 * 10^20) :
    Real.sqrt n * (Real.sqrt Real.pi * M/2) < (M:ℝ) + D := by
  have hi : (314159265358979323847:ℝ) * n * M^2 < 4 * ((M:ℝ)+D)^2 * 10^20 := by
    exact_mod_cast hd
  have hπ : Real.pi * 10^20 ≤ 314159265358979323847 := by
    linarith [Real.pi_lt_d20]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ
      (Nat.cast_nonneg n)) (sq_nonneg (M:ℝ))
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt Real.pi_pos.le]
  linarith only [hi,hmul]

/-- A backward edge to a smaller index is a certificate of a strict
vertical increase. The bottom of the square anchors every such chain. -/
private lemma exclude (n K : ℕ)
    (test : ∃ M D : ℕ, 0 < M ∧
      314159265358979323847 * n * M^2 < 4 * (M+D)^2 * 10^20 ∧
      ∀ x : Fin (K+1) → Fin D, (∃ i, (x i).val = 0) → 2*(x 0).val < D →
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2) : ¬ Packable n (K+1) := by
  obtain ⟨M,D,hm,hd,cert⟩ := test
  rintro ⟨f,hf,hsep⟩
  let σ := Tuple.sort (fun i => (f i).2)
  let s := Real.sqrt Real.pi * M/2
  have hp : (0 : ℝ) < s := by unfold s; positivity
  have hs : (2*radius)*s = M := by
    have h := Real.sqrt_pos.mpr Real.pi_pos
    unfold radius s
    field_simp
  let X (i) := ((f (σ i)).1 - radius)*s
  let Y (i) := ((f (σ i)).2 - radius)*s
  have box (a : ℝ) (l : radius ≤ a) (u : a ≤ Real.sqrt n - radius) :
      0 ≤ (a-radius)*s ∧ (a-radius)*s < (D:ℝ) := by
    have hroom : Real.sqrt n * s < (M:ℝ) + D := room n M D hm hd
    refine ⟨mul_nonneg (sub_nonneg.mpr l) hp.le,?_⟩
    linarith only [hroom,hs,mul_le_mul_of_nonneg_right u hp.le]
  have bx (i) : 0 ≤ X i ∧ X i < (D:ℝ) :=
    box _ (hf (σ i)).1 (hf (σ i)).2.1
  have by' (i) : 0 ≤ Y i ∧ Y i < (D:ℝ) :=
    box _ (hf (σ i)).2.2.1 (hf (σ i)).2.2.2
  let u (i) : Fin D := ⟨⌊X i⌋₊, (Nat.floor_lt (bx i).1).mpr (bx i).2⟩
  obtain ⟨x,x0,hx,ex⟩ := orient u
  obtain ⟨w,⟨a,ha⟩,step⟩ := cert x x0 hx
  have bound (i) : ((w i).val:ℝ) ≤ Y i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : 0 < (w i).val
      swap
      · rw [show (w i).val = 0 by omega,Nat.cast_zero]
        exact (by' i).1
      obtain ⟨j,hj,hw,gap⟩ := step i hi
      rw [ex] at gap
      have ord : (f (σ j)).2 ≤ (f (σ i)).2 :=
        Tuple.monotone_sort (fun i => (f i).2) hj.le
      have vy : Y j ≤ Y i := mul_le_mul_of_nonneg_right (sub_le_sub_right ord _) hp.le
      have dist : (M:ℝ)^2 ≤ (X i - X j)^2 + (Y i - Y j)^2 := by
        rw [← hs]
        dsimp only [X,Y]
        linear_combination s^2 * hsep (σ i) (σ j) (σ.injective.ne hj.ne')
      have hg : (↑((u i).val - (u j).val + ((u j).val - (u i).val)) + (1:ℝ))^2 +
          (↑((w i).val - (w j).val):ℝ)^2 ≤ (M:ℝ)^2 := by exact_mod_cast gap
      rw [Nat.cast_sub hw.le] at hg
      dsimp only [u] at hg
      have dx := rounding _ _ (bx i).1 (bx j).1
      have dy : ((w i).val - ((w j).val:ℝ))^2 < (Y i - Y j)^2 := by linarith only [dx,hg,dist]
      have hlt := sq_lt_sq.mp dy
      rw [abs_of_nonneg (sub_nonneg.mpr vy)] at hlt
      linarith only [hlt,ih j hj,le_abs_self ((w i).val-((w j).val:ℝ))]
  have h := bound a
  rw [ha] at h
  exact (by' a).2.not_ge h

def H1 : Prop :=
  ∀ n K : ℕ, (n,K) ∈ ([(41, 31), (43, 33), (44, 34), (45, 35), (47, 36), (48, 38), (50, 39), (51, 40), (52, 41), (54, 42), (55, 43)] : List (ℕ × ℕ)) →
    ∃ M D : ℕ, 0 < M ∧
      314159265358979323847 * n * M^2 < 4 * (M+D)^2 * 10^20 ∧
      ∀ x : Fin (K+1) → Fin D, (∃ i, (x i).val = 0) → 2*(x 0).val < D →
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

def H2 : Prop :=
  ∀ n K : ℕ, (n,K) ∈ ([(57, 44)] : List (ℕ × ℕ)) →
    ∃ M D : ℕ, 0 < M ∧
      314159265358979323847 * n * M^2 < 4 * (M+D)^2 * 10^20 ∧
      ∀ x : Fin (K+1) → Fin D, (∃ i, (x i).val = 0) → 2*(x 0).val < D →
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

def H3 : Prop :=
  ∀ n K : ℕ, (n,K) ∈ ([(59, 46), (60, 47), (61, 48), (62, 49), (63, 50), (65, 52), (67, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) →
    ∃ M D : ℕ, 0 < M ∧
      314159265358979323847 * n * M^2 < 4 * (M+D)^2 * 10^20 ∧
      ∀ x : Fin (K+1) → Fin D, (∃ i, (x i).val = 0) → 2*(x 0).val < D →
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337020_R1.H2 := by
  intro a b c n K hn
  have split : (n,K) ∈ ([(41, 31), (43, 33), (44, 34), (45, 35), (47, 36), (48, 38), (50, 39), (51, 40), (52, 41), (54, 42), (55, 43)] : List (ℕ × ℕ)) ∨
      (n,K) ∈ ([(57, 44)] : List (ℕ × ℕ)) ∨
      (n,K) ∈ ([(59, 46), (60, 47), (61, 48), (62, 49), (63, 50), (65, 52), (67, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using hn
  apply exclude
  exact split.elim (a n K) (fun h => h.elim (b n K) (c n K))

end OMA.R_oeis_a337020_R1_H2_R2
