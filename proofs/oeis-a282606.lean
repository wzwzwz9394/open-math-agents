import OMAStatements.S_oeis_a282606


/-!
A282606: the x-axis of Rule 489. The region behind the moving front repeats every 8 stages, moved by 8
(cone), and the strip |y| ≤ 2 left behind it repeats every 2 stages, whatever happens above it (still). Both
start from finite checks on whole grids stored as numbers, so no pattern is tabulated. The recurrence
follows by induction from its first values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a282606 PowerSeries

/-- The background: far from the origin all cells agree. -/
private def bg (t : ℕ) : Bool := decide (t % 2 = 1)

/-- One step of the rule on a whole grid stored as one number, on every bit at once. A bit tells
whether the cell differs from the background. -/
private def step (t c a b n s : ℕ) : ℕ :=
  if t % 2 = 0 then (a ||| b ||| n ||| s) ^^^ ((c ^^^ (a &&& b &&& n &&& s)) ||| ((a ^^^ b ^^^ n ^^^ s) &&& (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s))))
  else ((a &&& b &&& n &&& s) ^^^ (c ||| a ||| b ||| n ||| s)) ^^^ (c &&& (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s)))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
private def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step t (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

private theorem next (t : ℕ) (x y : ℤ) : cell 489 (t + 1) x y = (489 : ℕ).testBit ((cell 489 t x y).toNat +
    2 * ((cell 489 t (x + 1) y).toNat + (cell 489 t (x - 1) y).toNat + (cell 489 t x (y + 1)).toNat +
      (cell 489 t x (y - 1)).toNat)) := rfl

private def g (t k : ℕ) : Bool := (G t).testBit k ^^ bg t

private theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 489 t x y = g t (x + 256 * y + 32896).toNat := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, g, G, show bg 0 = false from rfl, Bool.xor_false, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x + 256 * y + 32896 = m + 256 := ⟨(x + 256 * y + 32640).toNat, by omega⟩
    rw [next, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      hm, show x + 1 + 256 * y + 32896 = (m + 257 : ℕ) by push_cast; omega,
      show x - 1 + 256 * y + 32896 = (m + 255 : ℕ) by push_cast; omega,
      show x + 256 * (y + 1) + 32896 = (m + 512 : ℕ) by push_cast; omega,
      show x + 256 * (y - 1) + 32896 = (m : ℕ) by omega,
      show ((m : ℤ) + 256).toNat = m + 256 by omega]
    obtain ⟨z, u, v⟩ | ⟨z, u, v⟩ : (t % 2 = 0 ∧ bg t = false ∧ bg (t + 1) = true) ∨ (¬(t % 2 = 0) ∧ bg t = true ∧ bg (t + 1) = false) := by
      simp [bg]
      omega
    all_goals
      simp only [g, G, step, z, u, v, reduceIte, Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, show 1 + (m + 256) = m + 257 by omega, show 256 + (m + 256) = m + 512 by omega,
        show m + 256 - 1 = m + 255 by omega, show m + 256 - 256 = m by omega,
        show m + 256 ≥ 1 by omega, show m + 256 ≥ 256 by omega, decide_true, Bool.true_and]
      generalize (G t).testBit (m + 256) = c, (G t).testBit (m + 257) = a, (G t).testBit (m + 255) = b,
        (G t).testBit (m + 512) = n, (G t).testBit m = s
      revert c a b n s
      decide

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 489 t x y = bg t := by
  induction t generalizing x y with
  | zero => simp [cell, bg]; omega
  | succ t ih =>
    rw [next, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [bg, h, Nat.add_mod] <;> decide

private theorem sym (t : ℕ) (x y : ℤ) : cell 489 t x y = cell 489 t y x ∧ cell 489 t (-x) y = cell 489 t x y := by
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

private theorem quad (t : ℕ) (x y : ℤ) : cell 489 t x y = cell 489 t x.natAbs y.natAbs := by
  have f (x y : ℤ) : cell 489 t x y = cell 489 t x.natAbs y := by
    rcases x.natAbs_eq with h | h
    · rw [← h]
    · conv_lhs => rw [h, (sym _ _ _).2]
  rw [f, (sym _ _ _).1, f, (sym _ _ _).1]

/-- The edge region repeats after 8 stages, moved by 8: it determines its own next stage. -/
private theorem cone (t : ℕ) (ht : 20 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 19) :
    cell 489 (t + 8) (x + 8) y = cell 489 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (20 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
      rfl
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (1 : ℤ) 20, ∀ y ∈ Finset.Icc (-9 : ℤ) 9, 20 + y.natAbs ≤ x + 19 →
      g 28 (x + 8 + 256 * y + 32896).toNat = g 20 (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 8 = t + 8 + 1 by omega]
    generalize t + 8 = u at ih ⊢
    simp only [next, show x + 8 + 1 = x + 1 + 8 by ring, show x + 8 - 1 = x - 1 + 8 by ring]
    rw [ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]

/-- Behind the edge the strip y ≤ 2 no longer changes, and row 2 does not see the row above it. -/
private theorem still (t : ℕ) (ht : 20 ≤ t) (x : ℤ) (hx : 0 ≤ x) (hk : x + 12 ≤ t) :
    (∀ y : ℤ, 0 ≤ y → y ≤ 2 → cell 489 (t + 2) x y = cell 489 t x y) ∧ (2 < x → ∀ u : Bool,
      (489 : ℕ).testBit ((cell 489 t x 2).toNat + 2 * ((cell 489 t (x + 1) 2).toNat + (cell 489 t (x - 1) 2).toNat +
        u.toNat + (cell 489 t x (2 - 1)).toNat)) = cell 489 (t + 1) x 2) := by
  induction t using Nat.strong_induction_on generalizing x with | _ t ih
  by_cases l : t < 28
  · have := (by decide +kernel : ∀ t ∈ Finset.Ico (20 : ℕ) 28, ∀ x ∈ Finset.Icc (0 : ℤ) 15, x + 12 ≤ t →
      (∀ y ∈ Finset.Icc (0 : ℤ) 2, g (t + 2) (x + 256 * y + 32896).toNat = g t (x + 256 * y + 32896).toNat) ∧
      (2 < x → ∀ u : Bool, (489 : ℕ).testBit ((g t (x + 256 * 2 + 32896).toNat).toNat + 2 *
        ((g t (x + 1 + 256 * 2 + 32896).toNat).toNat + (g t (x - 1 + 256 * 2 + 32896).toNat).toNat +
        u.toNat + (g t (x + 256 * (2 - 1) + 32896).toNat).toNat)) = g (t + 1) (x + 256 * 2 + 32896).toNat))
      t (by simp; omega) x (by simp; omega) hk
    refine ⟨fun y h0 h1 => ?_, ?_⟩
    · rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
      exact this.1 y (by simp; omega)
    · repeat rw [G_eq _ _ _ (by omega)]
      exact this.2
  by_cases k : x + 15 ≤ t
  · have q (s : ℕ) (hs : s < t) (h : 20 ≤ s) (z y : ℤ) (h0 : -1 ≤ y) (h1 : y ≤ 2) (h2 : -1 ≤ z) (h3 : z + 12 ≤ s) :
        cell 489 (s + 2) z y = cell 489 s z y := by
      rw [quad, quad s]
      exact (ih s hs h _ (by omega) (by omega)).1 _ (by omega) (by omega)
    constructor
    · intro y h0 h1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      push_cast at k
      have q := q s (by omega) (by omega)
      rw [add_right_comm]
      generalize e : cell 489 (s + 1) x y = r
      rw [next, q x y (by omega) h1 (by omega) (by omega), q (x + 1) y (by omega) h1 (by omega) (by omega),
        q (x - 1) y (by omega) h1 (by omega) (by omega), q x (y - 1) (by omega) (by omega) (by omega) (by omega)]
      rcases h1.eq_or_lt with rfl | h1
      · by_cases g : 2 < x
        · exact ((ih s (by omega) (by omega) x hx (by omega)).2 g _).trans e
        · rw [(sym (s + 2) x _).1, q (2 + 1) x (by omega) (by omega) (by omega) (by omega), (sym s (2 + 1) x).1, ← e, next]
      · rw [q x (y + 1) (by omega) (by omega) (by omega) (by omega), ← e, next]
    · intro g u
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      push_cast at k
      have q := q s (by omega) (by omega)
      have i := (ih s (by omega) (by omega) x hx (by omega)).2 g
      rw [next (s + 2), q x 2 (by omega) (by omega) (by omega) (by omega), q (x + 1) 2 (by omega) (by omega) (by omega) (by omega),
        q (x - 1) 2 (by omega) (by omega) (by omega) (by omega), q x (2 - 1) (by omega) (by omega) (by omega) (by omega), i, i]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 8 := ⟨x - 8, by ring⟩
    obtain ⟨i, j⟩ := ih s (by omega) (by omega) z (by omega) (by push_cast at hk; omega)
    push_cast at hk k
    refine ⟨fun y h0 h1 => ?_, fun _ => ?_⟩
    · rw [add_right_comm, cone _ (by omega) _ _ (by omega), cone _ (by omega) _ _ (by omega), i y h0 h1]
    · rw [add_right_comm s, add_right_comm z, add_sub_right_comm, cone _ (by omega) _ _ (by omega), cone _ (by omega) _ _ (by omega),
        cone _ (by omega) _ _ (by omega), cone _ (by omega) _ _ (by omega), cone _ (by omega) _ _ (by omega)]
      exact j (by omega)

private theorem rev (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if cell 489 n k 0 then (10 : ℤ) ^ k else 0 :=
  (Finset.sum_range_reflect _ _).symm.trans <| Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [show n - (n + 1 - 1 - k) = k by omega, show ((n + 1 - 1 - k : ℕ) : ℤ) - n = -k by omega, (sym _ _ _).2]

/-- The digit sum computed on the grid. -/
private def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if g n (k + 32896) then (10 : ℤ) ^ k else 0

private theorem a_eq (n : ℕ) (h : n < 50) : a n = d n := by
  rw [rev, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ _ (by omega)]
  rfl

private theorem tail (n : ℕ) (hn : 20 ≤ n) : a (n + 8 + 2) - a (n + 8) = 100000000 * (a (n + 2) - a n) := by
  have E (n : ℕ) : a (n + 2) - a n = ∑ k ∈ Finset.range (n + 3),
      ((if cell 489 (n + 2) k 0 then 1 else 0) - if k ≤ n ∧ cell 489 n k 0 then 1 else 0) * (10 : ℤ) ^ k := by
    have z : a n = ∑ k ∈ Finset.range (n + 3), if k ≤ n ∧ cell 489 n k 0 then (10 : ℤ) ^ k else 0 := by
      rw [rev]
      exact Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (by simp; omega) fun k h => by
        simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 h)]
    rw [z, rev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [E, E, show n + 8 + 3 = 8 + (n + 3) by omega, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, Nat.cast_add, add_comm ((8 : ℕ) : ℤ), Nat.cast_ofNat]
    by_cases h : k + 12 ≤ n
    · rw [(still (n + 8) (by omega) (k + 8) (by omega) (by push_cast; omega)).1 0 le_rfl (by omega),
        (still n hn k (by omega) (by omega)).1 0 le_rfl (by omega)]
      simp [show 8 + k ≤ n + 8 by omega, show k ≤ n by omega]
    · rw [add_right_comm, cone _ (by omega) _ _ (by simp; omega), cone _ (by omega) _ _ (by simp; omega)]
      simp only [show 8 + k ≤ n + 8 ↔ k ≤ n by omega]
      ring
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [(still (n + 8) (by omega) k (by omega) (by push_cast; omega)).1 0 le_rfl (by omega)]
    simp [show k ≤ n + 8 by omega]

private theorem rec (m : ℕ) : a (m + 14) = a (m + 12) + 10000 * a (m + 10) - 10000 * a (m + 8) := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 20
  · repeat rw [a_eq _ (by omega)]
    interval_cases m <;> decide +kernel
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 8 := ⟨m - 8, by omega⟩
    have i := ih l (by omega)
    have j := tail (l + 12) (by omega)
    have k := tail (l + 8) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a282606.main := by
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
    by_cases h : n < 14
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this] <;> ring
