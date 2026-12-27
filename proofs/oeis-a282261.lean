import OMAStatements.S_oeis_a282261


/-!
A282261: the x-axis of Rule 446. The region behind the moving front repeats every 16 stages, moved by 16
(cone), and the set S of cells near the axis left behind it repeats every 2 stages, whatever happens outside it (still). Both
start from finite checks on whole grids stored as numbers, so no pattern is tabulated. The recurrence
follows by induction from its first values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a282261 PowerSeries

/-- One step of the rule on a whole grid stored as one number, on every bit at once. -/
private def step (c a b n s : ℕ) : ℕ :=
  (c &&& (a &&& b &&& n &&& s)) ^^^ (c ||| ((a ^^^ b ^^^ n ^^^ s) ^^^ (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s))))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
private def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

private theorem next (t : ℕ) (x y : ℤ) : cell 446 (t + 1) x y = (446 : ℕ).testBit ((cell 446 t x y).toNat +
    2 * ((cell 446 t (x + 1) y).toNat + (cell 446 t (x - 1) y).toNat + (cell 446 t x (y + 1)).toNat +
      (cell 446 t x (y - 1)).toNat)) := rfl

private theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 446 t x y = (G t).testBit (x + 256 * y + 32896).toNat := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, G, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x + 256 * y + 32896 = m + 256 := ⟨(x + 256 * y + 32640).toNat, by omega⟩
    rw [next, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      hm, show x + 1 + 256 * y + 32896 = (m + 257 : ℕ) by push_cast; omega,
      show x - 1 + 256 * y + 32896 = (m + 255 : ℕ) by push_cast; omega,
      show x + 256 * (y + 1) + 32896 = (m + 512 : ℕ) by push_cast; omega,
      show x + 256 * (y - 1) + 32896 = (m : ℕ) by omega,
      show ((m : ℤ) + 256).toNat = m + 256 by omega]
    simp only [G, step, Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, show 1 + (m + 256) = m + 257 by omega, show 256 + (m + 256) = m + 512 by omega,
      show m + 256 - 1 = m + 255 by omega, show m + 256 - 256 = m by omega,
      show m + 256 ≥ 1 by omega, show m + 256 ≥ 256 by omega, decide_true, Bool.true_and]
    generalize (G t).testBit (m + 256) = c, (G t).testBit (m + 257) = a, (G t).testBit (m + 255) = b,
      (G t).testBit (m + 512) = n, (G t).testBit m = s
    revert c a b n s
    decide

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 446 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell]; omega
  | succ t ih =>
    rw [next, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    rfl

private theorem sym (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t y x ∧ cell 446 t (-x) y = cell 446 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    constructor
    · rw [next, next, (ih x y).1, (ih (x + 1) y).1, (ih (x - 1) y).1, (ih x (y + 1)).1, (ih x (y - 1)).1]
      congr 1
      ring
    · simp only [next, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, fun x y => (ih x y).2]
      congr 1
      ring

private theorem quad (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t x.natAbs y.natAbs := by
  have f (x y : ℤ) : cell 446 t x y = cell 446 t x.natAbs y := by
    rcases x.natAbs_eq with h | h
    · rw [← h]
    · conv_lhs => rw [h, (sym _ _ _).2]
  rw [f, (sym _ _ _).1, f, (sym _ _ _).1]

/-- The edge region repeats after 16 stages, moved by 16: it determines its own next stage. -/
private theorem cone (t : ℕ) (ht : 19 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 18) :
    cell 446 (t + 16) (x + 16) y = cell 446 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (19 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (1 : ℤ) 19, ∀ y ∈ Finset.Icc (-9 : ℤ) 9, 19 + y.natAbs ≤ x + 18 →
      (G 35).testBit (x + 16 + 256 * y + 32896).toNat = (G 19).testBit (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 16 = t + 16 + 1 by omega]
    generalize t + 16 = u at ih ⊢
    simp only [next, show x + 16 + 1 = x + 1 + 16 by ring, show x + 16 - 1 = x - 1 + 16 by ring]
    rw [ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]

/-- The cells that keep each other still; the bounds use the symmetries of the square. -/
private def S (x y : ℤ) : Prop := min x.natAbs y.natAbs = 0 ∨ min x.natAbs y.natAbs = 1 ∧ max x.natAbs y.natAbs % 8 ≠ 1 ∨ min x.natAbs y.natAbs = 2 ∧ 3 < max x.natAbs y.natAbs % 8 ∧ max x.natAbs y.natAbs % 8 < 6

private instance (x y : ℤ) : Decidable (S x y) := by
  unfold S
  infer_instance

private theorem fold (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t (max x.natAbs y.natAbs) (min x.natAbs y.natAbs) := by
  rw [quad]
  rcases le_total x.natAbs y.natAbs with h | h
  · rw [(sym _ _ _).1, max_eq_right (by omega), min_eq_left (by omega)]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]

/-- Behind the edge the cells of S no longer change, whatever the cells outside S are. -/
private theorem still (t : ℕ) (ht : 19 ≤ t) (x y : ℤ) (h0 : 0 ≤ y) (h1 : y ≤ x) (hy : S x y) (hk : x + 11 ≤ t) :
    cell 446 (t + 2) x y = cell 446 t x y ∧ ∀ e w n s : Bool, (S (x + 1) y → e = cell 446 t (x + 1) y) → (S (x - 1) y → w = cell 446 t (x - 1) y) → (S x (y + 1) → n = cell 446 t x (y + 1)) → (S x (y - 1) → s = cell 446 t x (y - 1)) →
      (446 : ℕ).testBit ((cell 446 t x y).toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) = cell 446 (t + 1) x y := by
  induction t using Nat.strong_induction_on generalizing x y with | _ t ih
  by_cases l : t < 35
  · have := (by decide +kernel : ∀ t ∈ Finset.Ico (19 : ℕ) 35, ∀ x ∈ Finset.Icc (0 : ℤ) 23, ∀ y ∈ Finset.Icc (0 : ℤ) 2, y ≤ x → S x y → x + 11 ≤ t →
      (G (t + 2)).testBit (x + 256 * y + 32896).toNat = (G t).testBit (x + 256 * y + 32896).toNat ∧ ∀ e w n s : Bool, (S (x + 1) y → e = (G t).testBit ((x + 1) + 256 * y + 32896).toNat) → (S (x - 1) y → w = (G t).testBit ((x - 1) + 256 * y + 32896).toNat) → (S x (y + 1) → n = (G t).testBit (x + 256 * (y + 1) + 32896).toNat) → (S x (y - 1) → s = (G t).testBit (x + 256 * (y - 1) + 32896).toNat) →
        (446 : ℕ).testBit (((G t).testBit (x + 256 * y + 32896).toNat).toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) = (G (t + 1)).testBit (x + 256 * y + 32896).toNat)
      t (by simp; omega) x (by simp; omega) y (by unfold S at hy; simp; omega) h1 hy hk
    unfold S at hy
    repeat rw [G_eq _ _ _ (by omega)]
    exact this
  by_cases k : x + 14 ≤ t
  · have q (r : ℕ) (hr : r < t) (h : 19 ≤ r) (z y : ℤ) (g : S z y) (h2 : z.natAbs + 11 ≤ r) (h3 : y.natAbs + 11 ≤ r) :
        cell 446 (r + 2) z y = cell 446 r z y := by
      rw [fold, fold r]
      exact (ih r hr h _ _ (by omega) (by omega) (by unfold S at *; omega) (by omega)).1
    have hy' := hy
    unfold S at hy'
    constructor
    · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      have q := q r (by omega) (by omega)
      have i := (ih r (by omega) (by omega) x y h0 h1 hy (by omega)).2 _ _ _ _ (q _ _ · (by omega) (by omega)) (q _ _ · (by omega) (by omega))
        (q _ _ · (by omega) (by omega)) (q _ _ · (by omega) (by omega))
      rw [← q x y hy (by omega) (by omega)] at i
      rw [add_right_comm, next]
      exact i
    · intro e w n s i₁ i₂ i₃ i₄
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
      have q := q r (by omega) (by omega)
      have i := (ih r (by omega) (by omega) x y h0 h1 hy (by omega)).2
      have j (u : ℤ) (v : ℤ) (b : Bool) (a : S u v → b = cell 446 (r + 2) u v) (h2 : u.natAbs + 11 ≤ r) (h3 : v.natAbs + 11 ≤ r) (g : S u v) :
          b = cell 446 r u v := (a g).trans (q u v g h2 h3)
      rw [next (r + 2), q x y hy (by omega) (by omega), i _ _ _ _ (j _ _ _ i₁ (by omega) (by omega)) (j _ _ _ i₂ (by omega) (by omega))
        (j _ _ _ i₃ (by omega) (by omega)) (j _ _ _ i₄ (by omega) (by omega)),
        i _ _ _ _ (q _ _ · (by omega) (by omega)) (q _ _ · (by omega) (by omega)) (q _ _ · (by omega) (by omega)) (q _ _ · (by omega) (by omega))]
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 16 := ⟨t - 16, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 16 := ⟨x - 16, by ring⟩
    push_cast at hk k
    unfold S at *
    obtain ⟨i, j⟩ := ih r (by omega) (by omega) z y h0 (by omega) (by omega) (by omega)
    rw [add_right_comm r, add_right_comm r, add_right_comm z, add_sub_right_comm, cone _ (by omega) z y (by omega), cone _ (by omega) z y (by omega), cone (r + 1) (by omega) z y (by omega)]
    refine ⟨i, fun e w n s i₁ i₂ i₃ i₄ => j e w n s (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)⟩
    · rw [i₁ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₂ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₃ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₄ (by omega), cone _ (by omega) _ _ (by omega)]

private theorem rev (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if cell 446 n k 0 then (10 : ℤ) ^ k else 0 :=
  (Finset.sum_range_reflect _ _).symm.trans <| Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [show n - (n + 1 - 1 - k) = k by omega, show ((n + 1 - 1 - k : ℕ) : ℤ) - n = -k by omega, (sym _ _ _).2]

/-- The digit sum computed on the grid. -/
private def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if (G n).testBit (k + 32896) then (10 : ℤ) ^ k else 0

private theorem a_eq (n : ℕ) (h : n < 50) : a n = d n := by
  rw [rev, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ _ (by omega)]
  rfl

private theorem tail (n : ℕ) (hn : 19 ≤ n) : a (n + 16 + 2) - a (n + 16) = 10000000000000000 * (a (n + 2) - a n) := by
  have E (n : ℕ) : a (n + 2) - a n = ∑ k ∈ Finset.range (n + 3),
      ((if cell 446 (n + 2) k 0 then 1 else 0) - if k ≤ n ∧ cell 446 n k 0 then 1 else 0) * (10 : ℤ) ^ k := by
    have z : a n = ∑ k ∈ Finset.range (n + 3), if k ≤ n ∧ cell 446 n k 0 then (10 : ℤ) ^ k else 0 := by
      rw [rev]
      exact Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (by simp; omega) fun k h => by
        simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 h)]
    rw [z, rev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [E, E, show n + 16 + 3 = 16 + (n + 3) by omega, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, Nat.cast_add, add_comm ((16 : ℕ) : ℤ), Nat.cast_ofNat]
    by_cases h : k + 11 ≤ n
    · rw [(still (n + 16) (by omega) (k + 16) 0 le_rfl (by omega) (by simp [S]) (by push_cast; omega)).1,
        (still n hn k 0 le_rfl (by omega) (by simp [S]) (by omega)).1]
      simp [show 16 + k ≤ n + 16 by omega, show k ≤ n by omega]
    · rw [add_right_comm, cone _ (by omega) _ _ (by simp; omega), cone _ (by omega) _ _ (by simp; omega)]
      simp only [show 16 + k ≤ n + 16 ↔ k ≤ n by omega]
      ring
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [(still (n + 16) (by omega) k 0 le_rfl (by omega) (by simp [S]) (by push_cast; omega)).1]
    simp [show k ≤ n + 16 by omega]

private theorem rec (m : ℕ) : a (m + 18) = a (m + 16) + 100000000 * a (m + 10) - 100000000 * a (m + 8) := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 27
  · repeat rw [a_eq _ (by omega)]
    interval_cases m <;> decide +kernel
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 16 := ⟨m - 16, by omega⟩
    have i := ih l (by omega)
    have j := tail (l + 16) (by omega)
    have k := tail (l + 8) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a282261.main := by
  refine ⟨?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
        coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
      rw [← map_ofNat C, coeff_C_mul]
    have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
      simpa using coeff_X_pow_mul' φ 1 n
    ext n
    simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, neg_mul, map_neg, e, x, coeff_X_pow_mul', coeff_mk,
      coeff_X_pow, coeff_X, coeff_one]
    by_cases h : n < 18
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this] <;> ring
