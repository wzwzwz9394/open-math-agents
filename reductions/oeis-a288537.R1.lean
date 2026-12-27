import OMAStatements.S_oeis_a288537

-- Reduction oeis-a288537.R1 of A288537: Array A(b,n) by upward antidiagonals (b>1, n>0): the eventual period of the RATS sequence in base b starting from n; 0 is for infi
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of three claims. `main` proves the middle one outright: the base-10
-- RATS orbit of 1 diverges (it is Conway's Creeper) and gains one digit 3 or 6 every 2 steps.
-- Indeed iter 10 1 20 = 1233334444 (kernel computation), and for every k >= 2
--   1 2 3^k 4^4  |->  5 5 6^k 7^4  |->  1 2 3^(k+1) 4^4
-- (column sums 5,6,7,7,6..6,7,7,6,5 without carries, then 12,12,13,13,12..12,13,13,12,12 with
-- carries; both sums are checked as identities in 10^j and the repunit R_j, with 9 R_j + 1 = 10^j).
-- The two open claims stay as steps:
--   H1 (Conway): every divergent base-10 RATS orbit joins the Creeper.
--   H2 (Thiel): in every base, every RATS orbit is eventually periodic or quasiperiodic.

namespace OMA.R_oeis_a288537_R1

open OMA.S_oeis_a288537

/-- Conway: every divergent base-10 RATS orbit eventually meets the orbit of `1` (the Creeper). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ p : ℕ, OMA.S_oeis_a288537.IsPeriod 10 n p) →
    ∃ K M : ℕ, OMA.S_oeis_a288537.iter 10 n K = OMA.S_oeis_a288537.iter 10 1 M

/-- Thiel: in every base, every RATS orbit is eventually periodic or quasiperiodic (one more
digit every `Q` steps, all other digit multiplicities unchanged). -/
def H2 : Prop :=
  ∀ b n : ℕ, 2 ≤ b → 1 ≤ n →
    (∃ p : ℕ, OMA.S_oeis_a288537.IsPeriod b n p) ∨
    (∃ Q K : ℕ, 1 ≤ Q ∧ ∀ k : ℕ, K ≤ k → ∃ d : ℕ, d < b ∧
      (Nat.digits b (OMA.S_oeis_a288537.iter b n (k + Q))).Perm
        (d :: Nat.digits b (OMA.S_oeis_a288537.iter b n k)))


theorem ofDigits_replicate (b d n : ℕ) :
    Nat.ofDigits b (List.replicate n d) = d * Nat.ofDigits b (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]; ring

theorem repunit (n : ℕ) : 9 * Nat.ofDigits 10 (List.replicate n 1) + 1 = 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

theorem rep_comm (j a : ℕ) (l : List ℕ) :
    List.replicate j a ++ a :: l = a :: (List.replicate j a ++ l) := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

theorem digits_LA (k : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate k 3 ++ [2, 1]))) = ([4, 4, 4, 4] ++ List.replicate k 3 ++ [2, 1]) := by
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl; simp [List.mem_replicate] at hl; omega
  · intro h; simp

theorem digits_LB (k : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate k 6 ++ [5, 5]))) = ([7, 7, 7, 7] ++ List.replicate k 6 ++ [5, 5]) := by
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl; simp [List.mem_replicate] at hl; omega
  · intro h; simp

theorem digits_SA (j : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (([5, 6, 7, 7] ++ List.replicate j 6 ++ [7, 7, 6, 5]))) = ([5, 6, 7, 7] ++ List.replicate j 6 ++ [7, 7, 6, 5]) := by
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl; simp [List.mem_replicate] at hl; omega
  · intro h; simp

theorem digits_SB (j : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (([2, 3, 4, 4] ++ List.replicate j 3 ++ [4, 4, 3, 3, 1]))) = ([2, 3, 4, 4] ++ List.replicate j 3 ++ [4, 4, 3, 3, 1]) := by
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl; simp [List.mem_replicate] at hl; omega
  · intro h; simp

theorem sum_A (j : ℕ) :
    Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (j + 2) 3 ++ [2, 1])) + revB 10 (Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (j + 2) 3 ++ [2, 1]))) =
      Nat.ofDigits 10 (([5, 6, 7, 7] ++ List.replicate j 6 ++ [7, 7, 6, 5])) := by
  rw [revB, digits_LA]
  have hLA : ([4, 4, 4, 4] ++ List.replicate (j + 2) 3 ++ [2, 1]) = [4, 4, 4, 4, 3, 3] ++ List.replicate j 3 ++ [2, 1] := by
    simp [List.replicate_succ]
  have hrev : (([4, 4, 4, 4] ++ List.replicate (j + 2) 3 ++ [2, 1])).reverse = [1, 2, 3, 3] ++ List.replicate j 3 ++ [4, 4, 4, 4] := by
    simp [List.replicate_succ, rep_comm]
  rw [hrev, hLA]
  simp only [Nat.ofDigits_append, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, pow_add]
  rw [ofDigits_replicate 10 3 j, ofDigits_replicate 10 6 j]
  have h := repunit j
  generalize Nat.ofDigits 10 (List.replicate j 1) = R at h ⊢
  generalize 10 ^ j = t at h ⊢
  norm_num [Nat.ofDigits]
  omega

theorem sum_B (j : ℕ) :
    Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5])) + revB 10 (Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5]))) =
      Nat.ofDigits 10 (([2, 3, 4, 4] ++ List.replicate j 3 ++ [4, 4, 3, 3, 1])) := by
  rw [revB, digits_LB]
  have hLB : ([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5]) = [7, 7, 7, 7, 6, 6] ++ List.replicate j 6 ++ [5, 5] := by
    simp [List.replicate_succ]
  have hrev : (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5])).reverse = [5, 5, 6, 6] ++ List.replicate j 6 ++ [7, 7, 7, 7] := by
    simp [List.replicate_succ, rep_comm]
  rw [hrev, hLB]
  simp only [Nat.ofDigits_append, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, pow_add]
  rw [ofDigits_replicate 10 6 j, ofDigits_replicate 10 3 j]
  have h := repunit j
  generalize Nat.ofDigits 10 (List.replicate j 1) = R at h ⊢
  generalize 10 ^ j = t at h ⊢
  norm_num [Nat.ofDigits]
  omega

theorem insD_perm (x : ℕ) (l : List ℕ) : (insD x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insD]
  | cons y l ih =>
    simp only [insD]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y l)

theorem descSort_perm (l : List ℕ) : (descSort l).Perm l := by
  induction l with
  | nil => simp [descSort]
  | cons x l ih => simp only [descSort]; exact (insD_perm x _).trans (ih.cons x)

theorem insD_pairwise (x : ℕ) (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    (insD x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insD]
  | cons y l ih =>
    simp only [insD]
    rw [List.pairwise_cons] at h
    split_ifs with hyx
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, h.1, h.2⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · have := h.1 z hz; omega
    · rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rcases List.mem_cons.1 ((insD_perm x l).subset hz) with rfl | hz'
      · omega
      · exact h.1 z hz'

theorem descSort_pairwise (l : List ℕ) : (descSort l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [descSort]
  | cons x l ih => simp only [descSort]; exact insD_pairwise x _ ih

theorem descSort_eq {l l' : List ℕ} (hp : l'.Perm l) (hs : l'.Pairwise (· ≥ ·)) :
    descSort l = l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (descSort_pairwise l) hs
    ((descSort_perm l).trans hp.symm)

theorem LB_pairwise (k : ℕ) : (([7, 7, 7, 7] ++ List.replicate k 6 ++ [5, 5])).Pairwise (· ≥ ·) := by
  simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate]
  omega

theorem LA_pairwise (k : ℕ) : (([4, 4, 4, 4] ++ List.replicate k 3 ++ [2, 1])).Pairwise (· ≥ ·) := by
  simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate]
  omega

theorem LB_perm_SA (j : ℕ) : (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5])).Perm (([5, 6, 7, 7] ++ List.replicate j 6 ++ [7, 7, 6, 5])) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
  split_ifs <;> simp_all <;> omega

theorem LA_perm_SB (j : ℕ) : (([4, 4, 4, 4] ++ List.replicate (j + 3) 3 ++ [2, 1])).Perm (([2, 3, 4, 4] ++ List.replicate j 3 ++ [4, 4, 3, 3, 1])) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
  split_ifs <;> simp_all <;> omega

theorem rats_A (j : ℕ) : rats 10 (Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (j + 2) 3 ++ [2, 1]))) = Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5])) := by
  rw [rats, sum_A, digits_SA, descSort_eq (LB_perm_SA j) (LB_pairwise _)]

theorem rats_B (j : ℕ) : rats 10 (Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate (j + 2) 6 ++ [5, 5]))) = Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (j + 3) 3 ++ [2, 1])) := by
  rw [rats, sum_B, digits_SB, descSort_eq (LA_perm_SB j) (LA_pairwise _)]

theorem iter20 : iter 10 1 20 = Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate 4 3 ++ [2, 1])) := by decide +kernel

theorem orbit (m : ℕ) : iter 10 1 (20 + 2 * m) = Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (m + 4) 3 ++ [2, 1])) ∧
    iter 10 1 (21 + 2 * m) = Nat.ofDigits 10 (([7, 7, 7, 7] ++ List.replicate (m + 4) 6 ++ [5, 5])) := by
  induction m with
  | zero =>
    refine ⟨iter20, ?_⟩
    show rats 10 (iter 10 1 20) = _
    rw [iter20]
    exact rats_A 2
  | succ m ih =>
    have hA : iter 10 1 (20 + 2 * (m + 1)) = Nat.ofDigits 10 (([4, 4, 4, 4] ++ List.replicate (m + 1 + 4) 3 ++ [2, 1])) := by
      have e : 20 + 2 * (m + 1) = (21 + 2 * m) + 1 := by ring
      rw [e, iter, ih.2]
      exact rats_B (m + 2)
    refine ⟨hA, ?_⟩
    have e : 21 + 2 * (m + 1) = (20 + 2 * (m + 1)) + 1 := by ring
    rw [e, iter, hA]
    exact rats_A (m + 3)

theorem not_period : ¬ ∃ p, IsPeriod 10 1 p := by
  rintro ⟨p, hp1, t, ht⟩
  have shift : ∀ i, iter 10 1 (t + i + p) = iter 10 1 (t + i) := by
    intro i
    induction i with
    | zero => simpa using ht
    | succ i ih =>
      have e1 : t + (i + 1) + p = (t + i + p) + 1 := by ring
      have e2 : t + (i + 1) = (t + i) + 1 := by ring
      rw [e1, e2, iter, iter, ih]
  have e : iter 10 1 (20 + 2 * (t + p)) = iter 10 1 (20 + 2 * t) := by
    have a1 : 20 + 2 * (t + p) = t + (20 + t + p) + p := by ring
    have a2 : t + (20 + t + p) = t + (20 + t) + p := by ring
    have a3 : 20 + 2 * t = t + (20 + t) := by ring
    rw [a1, shift, a2, shift, a3]
  rw [(orbit (t + p)).1, (orbit t).1] at e
  have := congrArg (fun x => (Nat.digits 10 x).length) e
  simp only [digits_LA] at this
  simp  at this
  omega

theorem quasi : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ d : ℕ, (d = 3 ∨ d = 6) ∧
    (Nat.digits 10 (iter 10 1 (k + 2))).Perm (d :: Nat.digits 10 (iter 10 1 k)) := by
  refine ⟨20, fun k hk => ?_⟩
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 20 + 2 * m ∨ k = 21 + 2 * m :=
    ⟨(k - 20) / 2, by omega⟩
  · refine ⟨3, Or.inl rfl, ?_⟩
    have e : 20 + 2 * m + 2 = 20 + 2 * (m + 1) := by ring
    rw [e, (orbit (m + 1)).1, (orbit m).1, digits_LA, digits_LA, List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
    split_ifs <;> simp_all <;> omega
  · refine ⟨6, Or.inr rfl, ?_⟩
    have e : 21 + 2 * m + 2 = 21 + 2 * (m + 1) := by ring
    rw [e, (orbit (m + 1)).2, (orbit m).2, digits_LB, digits_LB, List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
    split_ifs <;> simp_all <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288537.main := by
  intro h1 h2
  exact ⟨h1, ⟨not_period, quasi⟩, h2⟩

end OMA.R_oeis_a288537_R1
