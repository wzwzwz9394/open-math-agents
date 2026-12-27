import OMAReductions.R_arxiv_2208_00577_R2_H2_R1

-- Step arxiv-2208.00577.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2208.00577.R2.H2.R1
-- Credit: @istamenkovic

/- The hook identity of Graham Hawkes, arXiv:2208.00577, §9, Remark 2.
   The proof formalizes @brennanmceachran's interval count in LTS note 2558999,
   with the arm and leg conventions of @kumagi's reduction. See also Blasiak,
   Haiman, Morse, Pun and Seelinger, arXiv:2102.07931, Definition 5.4.1. -/
section

open OMA.S_arxiv_2208_00577 Finset

namespace HookCount

variable {r s : ℕ}

private def before (x : Steps r s) (i : Fin s) : ℕ :=
  ∑ k : Fin s, if k < i then (x k).val else 0

private def leg (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card

private def upper (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((s * (heightThrough x j - before x i) - r * (j.val - i.val + 1)) / s)

private def lower (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((r * (j.val - i.val) - s * (heightThrough x j - heightThrough x i)) / s)

private def contribution (x : Steps r s) (i j : Fin s) : ℕ :=
  if 0 < i.val ∧ i ≤ j ∧ j.val + 1 < s then
    min (if scaledExcess x i j < 0 then (x ⟨i.val - 1, by omega⟩).val else (x i).val)
      ((scaledExcess x i j).natAbs / s)
  else 0

private lemma through (x : Steps r s) (i : Fin s) :
    heightThrough x i = before x i + (x i).val := by
  have hi : (x i).val = ∑ k : Fin s, if k = i then (x k).val else 0 := by simp
  unfold heightThrough before
  rw [hi, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by split_ifs <;> omega

private lemma monotone_height (x : Steps r s) : Monotone (heightThrough x) :=
  fun _ _ h => sum_le_sum fun _ _ => by split_ifs <;> omega

private lemma before_eq {n : ℕ} (x : Steps r (n+1)) (i : Fin n) :
    before x i.succ = heightThrough x i.castSucc :=
  sum_congr rfl fun k _ => by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]

/-- A cell added at step i belongs to every column from i onwards. -/
private lemma leg_eq (x : Steps r s) {i j : Fin s} {c : ℕ}
    (hc : c ∈ Ico (before x i) (heightThrough x i)) :
    leg x j c = j.val - i.val := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hc
  have hset : univ.filter (fun k : Fin s => k < j ∧ c < heightThrough x k) = Ico i j := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    by_cases hik : i ≤ k
    · simp [hik, hhi.trans_le (monotone_height x hik)]
    · have hki : heightThrough x k ≤ before x i :=
        sum_le_sum fun l _ => by split_ifs <;> omega
      simp [hik, not_lt.mpr (hki.trans hlo)]
  unfold leg
  rw [hset, Fin.card_Ico]

/- The two failed hook tests occupy the initial and terminal intervals of
the block, respectively. This count follows @brennanmceachran, note 2558999. -/
private lemma block (s r A B H L W : ℕ) (hs : 0 < s) (hW : A + W = B) (hbh : B ≤ H) :
    min W ((s*(H-A) - r*(L+1))/s) + min W ((r*L - s*(H-B))/s) +
      (∑ c ∈ Ico A B, if s*(H-1-c) < r*(L+1) ∧ r*L < s*(H-1-c+1) then 1 else 0) = W := by
  generalize hu : (s*(H-A) - r*(L+1))/s = u
  generalize hv : (r*L - s*(H-B))/s = v
  have cut₁ : min W u = ∑ c ∈ Ico A B, if c < A + u then 1 else 0 := by
    rw [← card_filter, Ico_filter_lt, Nat.card_Ico]
    omega
  have cut₂ : min W v = ∑ c ∈ Ico A B, if B - v ≤ c then 1 else 0 := by
    rw [← card_filter, Ico_filter_le, Nat.card_Ico]
    omega
  rw [cut₁, cut₂, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ Ico A B, 1 := sum_congr rfl fun c hc => by
      have := mem_Ico.mp hc
      have k₁ : c+1-A ≤ u ↔ (c+1-A)*s ≤ s*(H-A) - r*(L+1) := hu ▸ Nat.le_div_iff_mul_le hs
      have k₂ : B-c ≤ v ↔ (B-c)*s ≤ r*L - s*(H-B) := hv ▸ Nat.le_div_iff_mul_le hs
      have e₁ : (c+1-A)*s + s*(H-1-c) = s*(H-A) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show c+1-A + (H-1-c) = H-A by omega]
      have e₂ : (B-c)*s + s*(H-B) = s*(H-1-c+1) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show B-c + (H-B) = H-1-c+1 by omega]
      have := Nat.mul_pos (show 0 < c+1-A by omega) hs
      have := Nat.mul_pos (show 0 < B-c by omega) hs
      simp only [Nat.mul_add, Nat.mul_one] at *
      split_ifs <;> omega
    _ = W := by simp; omega

private lemma signed_parts (a b u v s : ℕ) :
    min (if (a : ℤ) - b < 0 then v else u) (((a : ℤ) - b).natAbs / s) =
      min u ((a-b)/s) + min v ((b-a)/s) := by
  split
  · next h =>
      have hz : a - b = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = b - a := by omega
      simp [hz, ha]
  · next h =>
      have hz : b - a = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = a - b := by omega
      simp [hz, ha]

private lemma excess_eq (x : Steps r s) {i j : Fin s} (h : i ≤ j) :
    scaledExcess x i j =
      ((s * (heightThrough x j - before x i) : ℕ) : ℤ) -
      ((r * (j.val - i.val + 1) : ℕ) : ℤ) := by
  have hsum : heightThrough x j = before x i +
      ∑ k : Fin s, if i ≤ k ∧ k ≤ j then (x k).val else 0 := by
    unfold heightThrough before
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> omega
  unfold scaledExcess
  rw [hsum, Nat.add_sub_cancel_left]
  push_cast [Int.natCast_sub (show i.val ≤ j.val from h)]
  rfl

/-- One positive excess counts upper failures of this block. One negative
excess counts lower failures of the previous block. -/
private lemma piece {n : ℕ} (x : Steps r (n+1)) {i : Fin n} {j : Fin (n+1)}
    (h : i.succ ≤ j) (hj : j.val+1 < n+1) :
    contribution x i.succ j = upper x i.succ j + lower x i.castSucc j := by
  have el : j.val - i.castSucc.val = j.val - i.succ.val + 1 := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega
  unfold contribution
  rw [if_pos ⟨by simp, h, hj⟩, excess_eq x h]
  unfold upper lower
  rw [← before_eq, el]
  exact signed_parts _ _ _ _ _

private def goodCell (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  let a := heightThrough x j - 1 - c
  let l := leg x j c
  if s * a < r * (l+1) ∧ r * l < s * (a+1) then 1 else 0

/-- Walk up the column block by block. The path bound handles the
initial block, and the last block has no lower failures. -/
private lemma count_column (x : Steps r s) (hx : IsDyck x) (j : Fin s)
    (hj : j.val+1 < s) :
    (∑ i, contribution x i j) + (∑ c ∈ range (heightThrough x j), goodCell x j c) =
      heightThrough x j := by
  have blk (i) (hij : i ≤ j) : upper x i j + lower x i j +
      ∑ c ∈ Ico (before x i) (heightThrough x i), goodCell x j c = (x i).val := by
    refine Eq.trans ?_ (block s r _ _ _ (j.val-i.val) _ (by omega) (through x i).symm
      (monotone_height x hij))
    unfold upper lower
    congr 1
    exact sum_congr rfl fun c hc => by simp only [goodCell, leg_eq x hc]
  cases s
  · omega
  have key (i) : i ≤ j → (∑ k ∈ Iic i, contribution x k j) +
      (∑ c ∈ range (heightThrough x i), goodCell x j c) + lower x i j = heightThrough x i := by
    induction i using Fin.induction with
    | zero =>
      intro h
      have h1 := blk _ h
      have h2 := through x 0
      have b : before x 0 = 0 := by simp [before]
      have : upper x 0 j = 0 := by simp [upper, b, Nat.sub_eq_zero_of_le (hx.2 j hj).le]
      rw [b] at h1 h2
      rw [sum_eq_zero fun k hk => by simp at hk; simp [hk, contribution], range_eq_Ico]
      omega
    | succ i ih =>
      intro h
      have h1 := blk _ h
      have h2 := through x i.succ
      rw [before_eq] at h1 h2
      have := ih (i.castSucc_lt_succ.le.trans h)
      have := piece x h hj
      have e : Iic i.succ = insert i.succ (Iic i.castSucc) := by
        ext
        simp [Fin.le_def, Fin.ext_iff]
        omega
      rw [e, sum_insert (by simp [Fin.le_def]),
        ← sum_range_add_sum_Ico _ (monotone_height x i.castSucc_lt_succ.le)]
      omega
  have e : ∑ k ∈ Iic j, contribution x k j = ∑ k, contribution x k j :=
    sum_subset (subset_univ _) fun k _ hk => if_neg fun h => hk (mem_Iic.mpr h.2.1)
  have := key j le_rfl
  have : lower x j j = 0 := by simp [lower]
  omega

end HookCount

open HookCount in
theorem OMA.solution : OMA.R_arxiv_2208_00577_R2_H2_R1.H1 := by
  classical
  intro r s _ hs _ good x hx
  simp only [good, degree]
  rw [← OMA.R_arxiv_2208_00577_R2_H2_R1.weights hs x, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val+1 < s
  · rw [if_pos hj, if_pos hj]
    exact count_column x (mem_filter.mp hx).2 j hj
  · simp [hj]

end
