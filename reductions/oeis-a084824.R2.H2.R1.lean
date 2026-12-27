import OMAReductions.R_oeis_a084824_R2

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A084824
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156850
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383396

/-!
# Spheres in a cube by horizontal cells and vertical paths

The scale M and side D are integers. The cube of side D/M strictly
contains the box of possible centres, after removing the radii.
Order centres by height, reflect and translate the two horizontal
coordinates, and swap axes if needed. Both coordinate words start
in the near half, the first pair is ordered, and each word uses zero.

A labelling certifies that a forward chain of vertical gaps reaches D.
Such a chain contradicts the strict side bound. For any fixed M and D
all of the word and label quantifiers range over finite sets.
-/
namespace OMA.R_oeis_a084824_R2_H2_R1
open OMA.S_oeis_a084824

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


/-- A finite horizontal word, sorted by the third coordinate, forces
strict increases along its labelled edges. The terminal label is too high. -/
private lemma exclude (v K : ℕ)
    (cert : ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
    ∀ x y : Fin (K+1) → Fin D,
      (∃ i, (x i).val = 0) → (∃ i, (y i).val = 0) →
      (x 0).val ≤ (y 0).val → 2*(y 0).val < D →
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((y i).val - (y j).val + ((y j).val - (y i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2) :
    ¬ Packable ((v:ℝ)^(1/3:ℝ)) (K+1) := by
  obtain ⟨M,D,hm,hd,C⟩ := cert
  rintro ⟨c,hc,hs⟩
  let e := (v:ℝ)^(1/3:ℝ)
  have he : e^3 = v := by
    simpa only [e, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (v:ℝ)) (by positivity) (by decide : (3:ℕ) ≠ 0)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have size : e*M < (M:ℝ)+D := by
    have h : (e*M)^3 < ((M:ℝ)+D)^3 := by
      rw [mul_pow, he]
      exact_mod_cast hd
    exact lt_of_not_ge (fun bad => h.not_ge (pow_le_pow_left₀ (by positivity) bad 3))
  let σ := Tuple.sort (fun i => c i 2)
  let p (i) (t : Fin 3) := (c (σ i) t - 1/2) * (M:ℝ)
  have box (i t) : 0 ≤ p i t ∧ p i t < D := by
    obtain ⟨hl,hu⟩ := hc (σ i) t
    change c (σ i) t ≤ e - 1/2 at hu
    unfold p
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hl) hm'.le
    linarith [mul_le_mul_of_nonneg_right hu hm'.le]
  let u (t : Fin 3) (i) : Fin D :=
    ⟨⌊p i t⌋₊,(Nat.floor_lt (box i t).1).mpr (box i t).2⟩
  obtain ⟨x,x0,hx,ex⟩ := orient (u 0)
  obtain ⟨y,y0,hy,ey⟩ := orient (u 1)
  obtain ⟨w,⟨a,ha⟩,step⟩ :
      ∃ w : Fin (K+1) → Fin (D+1),
        (∃ i, (w i).val = D) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((y i).val - (y j).val + ((y j).val - (y i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2 := by
    rcases le_total (x 0).val (y 0).val with h|h
    · exact C x y x0 y0 h hy
    obtain ⟨w,ht,hw⟩ := C y x y0 x0 h hx
    refine ⟨w,ht,?_⟩
    intro i hi
    obtain ⟨j,hj,hlt,hg⟩ := hw i hi
    exact ⟨j,hj,hlt,by rw [add_comm (_^2) (_^2)]; exact hg⟩
  have bound (i) : ((w i).val:ℝ) ≤ p i 2 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : 0 < (w i).val
      swap
      · rw [show (w i).val = 0 by omega,Nat.cast_zero]
        exact (box i 2).1
      obtain ⟨j,hj,hw,gap⟩ := step i hi
      rw [ex,ey] at gap
      have vz : p j 2 ≤ p i 2 := by
        have ord : c (σ j) 2 ≤ c (σ i) 2 :=
          Tuple.monotone_sort (fun i => c i 2) hj.le
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right ord _) hm'.le
      have sep := pow_le_pow_left₀ (by norm_num) (hs (σ i) (σ j) (σ.injective.ne hj.ne')) 2
      rw [one_pow, EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at sep
      simp only [Real.dist_eq, sq_abs] at sep
      have dist : (M:ℝ)^2 ≤ (p i 0 - p j 0)^2 + (p i 1 - p j 1)^2 + (p i 2 - p j 2)^2 := by
        dsimp only [p]
        linear_combination (M:ℝ)^2 * sep
      have ha := rounding _ _ (box i 0).1 (box j 0).1
      have hb := rounding _ _ (box i 1).1 (box j 1).1
      have hg : (↑((u 0 i).val - (u 0 j).val + ((u 0 j).val - (u 0 i).val)) + (1:ℝ))^2 +
          (↑((u 1 i).val - (u 1 j).val + ((u 1 j).val - (u 1 i).val)) + (1:ℝ))^2 +
          (↑((w i).val - (w j).val):ℝ)^2 ≤ (M:ℝ)^2 := by exact_mod_cast gap
      rw [Nat.cast_sub hw.le] at hg
      dsimp only [u] at hg
      have hv : ((w i).val - ((w j).val:ℝ))^2 < (p i 2 - p j 2)^2 := by linarith only [ha,hb,dist,hg]
      have hlt := sq_lt_sq.mp hv
      rw [abs_of_nonneg (sub_nonneg.mpr vz)] at hlt
      linarith only [hlt, ih j hj, le_abs_self ((w i).val - ((w j).val:ℝ))]
  have h := bound a
  rw [ha] at h
  exact (box a 2).2.not_ge h

def H1 : Prop :=
  ∀ v ∈ ([20, 22] : List ℕ),
    let K := data.getD (v-1) 0
    ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (K+1) → Fin D,
        (∃ i, (x i).val = 0) → (∃ i, (y i).val = 0) →
        (x 0).val ≤ (y 0).val → 2*(y 0).val < D →
        ∃ w : Fin (K+1) → Fin (D+1),
          (∃ i, (w i).val = D) ∧
          ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
            ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
            ((y i).val - (y j).val + ((y j).val - (y i).val) + 1)^2 +
            ((w i).val - (w j).val)^2 ≤ M^2

def H2 : Prop :=
  ∀ v ∈ ([24, 25, 26] : List ℕ),
    let K := data.getD (v-1) 0
    ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (K+1) → Fin D,
        (∃ i, (x i).val = 0) → (∃ i, (y i).val = 0) →
        (x 0).val ≤ (y 0).val → 2*(y 0).val < D →
        ∃ w : Fin (K+1) → Fin (D+1),
          (∃ i, (w i).val = D) ∧
          ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
            ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
            ((y i).val - (y j).val + ((y j).val - (y i).val) + 1)^2 +
            ((w i).val - (w j).val)^2 ≤ M^2

def H3 : Prop :=
  ∀ v ∈ ([30, 33, 34] : List ℕ),
    let K := data.getD (v-1) 0
    ∃ M D : ℕ, 0 < M ∧ v * M^3 < (M+D)^3 ∧
      ∀ x y : Fin (K+1) → Fin D,
        (∃ i, (x i).val = 0) → (∃ i, (y i).val = 0) →
        (x 0).val ≤ (y 0).val → 2*(y 0).val < D →
        ∃ w : Fin (K+1) → Fin (D+1),
          (∃ i, (w i).val = D) ∧
          ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
            ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
            ((y i).val - (y j).val + ((y j).val - (y i).val) + 1)^2 +
            ((w i).val - (w j).val)^2 ≤ M^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a084824_R2.H2 := by
  intro a b c v hv
  have split : v ∈ ([20,22] : List ℕ) ∨ v ∈ ([24,25,26] : List ℕ) ∨ v ∈ ([30,33,34] : List ℕ) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hv
  apply exclude
  exact split.elim (a v) (fun h => h.elim (b v) (c v))

end OMA.R_oeis_a084824_R2_H2_R1
