import OMAReductions.R_oeis_a085807_R1

-- Reduction oeis-a085807.R1.H1.R3 of step oeis-a085807.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085807_R1_H1_R3

open Finset OMA.S_oeis_a085807

/-! Sweep rows from top to bottom, replacing the exchanged matrix G
by the original A. The mixed cofactor at (i,j) uses A strictly above
row i and G strictly below. The pinned equation σ i = j removes column
j, and its product omits row i.

These cofactors are nonnegative integers. The upper and lower diagonal
sums need not agree, since the sweep breaks transpose symmetry. Each
hypothesis asks for a comparison only after summing one entire directed
diagonal. Individual cofactor differences can have either sign.

For a finite check, compute each mixed cofactor by splitting the
columns other than j between the prefix and suffix rows. Integer
subset dynamic programming gave both directed inequalities for all
455, 2615, 23639 and 184919 admissible profiles of orders 7 through 10.
This is empirical evidence only. Neither inequality is assumed to
hold for mixed matrices without the Toeplitz profile conditions.
-/

theorem sweep_product {n : ℕ} (a b : Fin n → ℤ) :
    (∏ i, a i) - (∏ i, b i) =
      ∑ i : Fin n, (a i - b i) *
        ∏ k ∈ univ.erase i, if k < i then a k else b k := by
  let h (t : ℕ) (k : Fin n) := if k.val < t then a k else b k
  let p (t : ℕ) := ∏ k, h t k
  have step (i : Fin n) :
      p (i.val+1) - p i.val = (a i - b i) *
        ∏ k ∈ univ.erase i, if k < i then a k else b k := by
    have same : (∏ k ∈ univ.erase i, h (i.val+1) k) = ∏ k ∈ univ.erase i, h i.val k := by
      apply prod_congr rfl
      intro k hk
      have ne := (mem_erase.mp hk).1
      have iff : k.val < i.val + 1 ↔ k.val < i.val := by omega
      simp only [h, iff]
    unfold p
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (h i.val) (mem_univ i),
      same, ← sub_mul]
    have h1 : h (i.val + 1) i = a i := if_pos (Nat.lt_succ_self _)
    have h0 : h i.val i = b i := if_neg (lt_irrefl _)
    rw [h1, h0]
    rfl
  have endpts : p n = ∏ k, a k := prod_congr rfl (fun i _ => if_pos i.isLt)
  have start : p 0 = ∏ k, b k := prod_congr rfl (fun i _ => if_neg (Nat.not_lt_zero _))
  simp_rw [← step]
  rw [Fin.sum_univ_eq_sum_range (fun t => p (t+1) - p t), sum_range_sub, endpts, start]

theorem sweep_permanent {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℤ) :
    let M (i j : Fin n) := ∑ σ : Equiv.Perm (Fin n), if σ i = j then
      (∏ k ∈ univ.erase i, if k < i then A k (σ k) else G k (σ k)) else 0
    matrixPerm A - matrixPerm G = ∑ i, ∑ j, (A i j - G i j) * M i j := by
  dsimp only [matrixPerm]
  rw [← sum_sub_distrib]
  simp_rw [sweep_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  apply sum_congr rfl
  intro σ _
  simp [mul_ite]

private theorem band_change (d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℕ) (i j : ℕ) (w : ℤ) :
    let a := Int.natAbs ((i : ℤ) - j)
    ((f a : ℤ) - (f (Equiv.swap d (d+1) a) : ℤ)) * w =
      ((f d : ℤ) - f (d+1)) *
        (((if i+d = j then w else 0) - (if i+(d+1) = j then w else 0)) +
         ((if j+d = i then w else 0) - (if j+(d+1) = i then w else 0))) := by
  intro a
  have ha : a = d ↔ i+d = j ∨ j+d = i := by unfold a; omega
  have hb : a = d+1 ↔ i+(d+1) = j ∨ j+(d+1) = i := by unfold a; omega
  by_cases h : a = d
  · rcases ha.mp h with e | e
    · simp [h, e, show ¬j+d=i by omega, show ¬j+(d+1)=i by omega,
        show ¬i+(d+1)=j by omega]
    · simp [h, e, show ¬i+d=j by omega, show ¬i+(d+1)=j by omega,
        show ¬j+(d+1)=i by omega]
  by_cases h' : a = d+1
  · rcases hb.mp h' with e | e
    · rw [h', Equiv.swap_apply_right, if_neg (show ¬i+d=j by omega), if_pos e,
        if_neg (show ¬j+d=i by omega), if_neg (show ¬j+(d+1)=i by omega)]
      ring
    · rw [h', Equiv.swap_apply_right, if_neg (show ¬i+d=j by omega),
        if_neg (show ¬i+(d+1)=j by omega), if_neg (show ¬j+d=i by omega), if_pos e]
      ring
  rw [Equiv.swap_apply_of_ne_of_ne h h', if_neg (show ¬i+d=j by omega),
    if_neg (show ¬i+(d+1)=j by omega), if_neg (show ¬j+d=i by omega),
    if_neg (show ¬j+(d+1)=i by omega)]
  ring

theorem directed_decomposition (n d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℕ) :
    let A := toeplitzMatrix n f
    let G := toeplitzMatrix n (f ∘ Equiv.swap d (d+1))
    let M (i j : Fin n) := ∑ σ : Equiv.Perm (Fin n), if σ i = j then
      (∏ k ∈ univ.erase i, if k < i then A k (σ k) else G k (σ k)) else 0
    let U (e : ℕ) := ∑ i : Fin n, ∑ j : Fin n, if i.val + e = j.val then M i j else 0
    let V (e : ℕ) := ∑ i : Fin n, ∑ j : Fin n, if j.val + e = i.val then M i j else 0
    matrixPerm A - matrixPerm G =
      ((f d : ℤ) - f (d+1)) * ((U d - U (d+1)) + (V d - V (d+1))) := by
  intro A G M U V
  rw [sweep_permanent]
  unfold U V
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  exact band_change d hd f i.val j.val (M i j)

/-- The upper directed diagonal sum falls when moving one band out. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → 2 * d < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n f
    let G := toeplitzMatrix n (f ∘ Equiv.swap d (d+1))
    let M (i j : Fin n) := ∑ σ : Equiv.Perm (Fin n), if σ i = j then
      (∏ k ∈ univ.erase i, if k < i then A k (σ k) else G k (σ k)) else 0
    let U (e : ℕ) := ∑ i : Fin n, ∑ j : Fin n, if i.val + e = j.val then M i j else 0
    U (d+1) ≤ U d

/-- The lower directed diagonal sum falls for the same row order. -/
def H2 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → 2 * d < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n f
    let G := toeplitzMatrix n (f ∘ Equiv.swap d (d+1))
    let M (i j : Fin n) := ∑ σ : Equiv.Perm (Fin n), if σ i = j then
      (∏ k ∈ univ.erase i, if k < i then A k (σ k) else G k (σ k)) else 0
    let V (e : ℕ) := ∑ i : Fin n, ∑ j : Fin n, if j.val + e = i.val then M i j else 0
    V (d+1) ≤ V d

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1.H1 := by
  intro up down n r d f hn hd hdr hr half hz bij fixed top small
  have hu := up n r d f hn hd hdr hr half hz bij fixed top small
  have hv := down n r d f hn hd hdr hr half hz bij fixed top small
  have gap : (0 : ℤ) ≤ (f d : ℤ) - f (d+1) := by omega
  apply sub_nonneg.mp
  rw [directed_decomposition n d hd f]
  exact mul_nonneg gap (add_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))

end OMA.R_oeis_a085807_R1_H1_R3
