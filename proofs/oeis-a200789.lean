import OMAStatements.S_oeis_a200789


/-!
A200789: arrays x of length 7 with entries 0..n and no i with x(i) < x(i+1) < x(i+2). Only the level sets, the
positions where x is below v, matter: such an i shows at the step from v = x(i+1) to v + 1, as a condition on the two
level sets (ok, good_iff). So the arrays are counted by chains of sets of positions (F, card_Y), one step for each
value. The count is linear in the previous one, so the recurrence only needs a finite check at the start of the
chain (rec), and the generating function follows from it.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a200789 PowerSeries

/-- Sum of g (2 ^ k * u + s) over all k-bit numbers s whose bits are contained in those of t. -/
private noncomputable def z (g : ℕ → ℕ) (t k : ℕ) : ℕ → ℕ :=
  k.rec g fun k f u => Nat.add (f (Nat.mul 2 u)) (bif t.testBit k then f (Nat.succ (Nat.mul 2 u)) else 0)

private theorem z_eq (g : ℕ → ℕ) (t k u : ℕ) :
    z g t k u = ∑ s ∈ Finset.range (2 ^ k), if ∀ i < k, s.testBit i → t.testBit i then g (2 ^ k * u + s) else 0 := by
  induction k generalizing u with
  | zero => simp [z]
  | succ k ih =>
    rw [show z g t (k + 1) u = z g t k (2 * u) + bif t.testBit k then z g t k (2 * u + 1) else 0 from rfl, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs := Finset.mem_range.1 hs
      simp only [Nat.forall_lt_succ_right]
      simp [Nat.testBit_lt_two_pow hs, show (2 ^ k + 2 ^ k) * u = 2 ^ k * (2 * u) by ring]
    · cases h : t.testBit k
      · refine (Finset.sum_eq_zero fun s hs => if_neg fun q => ?_).symm
        have := q k (by omega)
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Finset.mem_range.1 hs), h] at this
        simp at this
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [show (2 ^ k + 2 ^ k) * u + (2 ^ k + s) = 2 ^ k * (2 * u + 1) + s by ring]
        refine if_congr ?_ rfl rfl
        rw [Nat.forall_lt_succ_right, h]
        simp only [implies_true, and_true]
        exact forall₂_congr fun i hi => by rw [Nat.testBit_two_pow_add_gt hi]

/-- The condition on two consecutive level sets (sets of positions, read in binary). -/
private def ok (s t : ℕ) : Prop := ∀ i < 5, ¬(s.testBit i ∧ ((s ^^^ t) >>> 1).testBit i ∧ ((127 ^^^ t) >>> 2).testBit i)

private instance (s t : ℕ) : Decidable (ok s t) := by
  unfold ok
  infer_instance

/-- Zero exactly when the condition holds. -/
private def w (s t : ℕ) : ℕ := s &&& ((s ^^^ t) >>> 1) &&& ((127 ^^^ t) >>> 2) &&& 31

private theorem w_eq (s t : ℕ) : w s t = 0 ↔ ok s t := by
  have e (j : ℕ) : (w s t).testBit j = (((s.testBit j && ((s ^^^ t) >>> 1).testBit j) && ((127 ^^^ t) >>> 2).testBit j) && decide (j < 5)) := by
    rw [w, show 31 = 2 ^ 5 - 1 by rfl, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  constructor
  · intro h j hj k
    have := e j
    rw [h, k.1, k.2.1, k.2.2] at this
    simp [hj] at this
  · refine fun h => Nat.eq_of_testBit_eq fun j => ?_
    rw [e, Nat.zero_testBit]
    by_cases hj : j < 5
    · by_contra g
      simp only [Bool.not_eq_false, Bool.and_eq_true] at g
      exact h j hj ⟨g.1.1.1, g.1.1.2, g.1.2⟩
    · simp [hj]

/-- The number of chains of n + 1 level sets that end in t. -/
private noncomputable def F (n : ℕ) : ℕ → ℕ :=
  n.rec (fun t => if t = 0 then 1 else 0) fun _ f t => z (fun s => Nat.mul (f s) (Nat.sub 1 (w s t))) t 7 0

private theorem F_succ (k : ℕ) (hk : k = 7) (n t : ℕ) : F (n + 1) t =
    ∑ s ∈ Finset.range (2 ^ k), if ∀ i < k, s.testBit i → t.testBit i then if ok s t then F n s else 0 else 0 := by
  subst hk
  have e (s) : F n s * (1 - w s t) = if ok s t then F n s else 0 := by
    split_ifs with h
    · simp [(w_eq s t).2 h]
    · rw [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 fun g => h ((w_eq s t).1 g)), mul_zero]
  rw [show F (n + 1) t = z (fun s => F n s * (1 - w s t)) t 7 0 from rfl, z_eq]
  simp only [e, mul_zero, zero_add]

/-- The positions where x is below v. -/
private def lev (x : Fin 7 → ℕ) (v : ℕ) : ℕ := Nat.ofBits fun k => decide (x k < v)

private theorem lev_bit (x : Fin 7 → ℕ) (v : ℕ) (k : Fin 7) : (lev x v).testBit k = decide (x k < v) :=
  Nat.testBit_ofBits_lt _ _ k.2

private theorem ext {s t : ℕ} (hs : s < 2 ^ 7) (ht : t < 2 ^ 7) (h : ∀ k : Fin 7, s.testBit k = t.testBit k) : s = t :=
  Nat.eq_of_testBit_eq fun i => if hi : i < 7 then h ⟨i, hi⟩ else by
    have := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (hs.trans_le this), Nat.testBit_lt_two_pow (ht.trans_le this)]

/-- The arrays with values below n on t and equal to n elsewhere whose level sets satisfy the condition. -/
private def Y (n t : ℕ) : Finset (Fin 7 → ℕ) :=
  (Fintype.piFinset fun k : Fin 7 => if t.testBit k then Finset.range n else {n}).filter fun x => ∀ v < n, ok (lev x v) (lev x (v + 1))

private theorem mem (n t : ℕ) (x : Fin 7 → ℕ) : x ∈ Y n t ↔ (∀ k : Fin 7, if t.testBit k then x k < n else x k = n) ∧
    ∀ v < n, ok (lev x v) (lev x (v + 1)) := by
  rw [Y, Finset.mem_filter, Fintype.mem_piFinset]
  exact and_congr_left fun _ => forall_congr' fun k => by split_ifs <;> simp

private theorem lt (x : Fin 7 → ℕ) (v : ℕ) : lev x v < 2 ^ 7 := Nat.ofBits_lt_two_pow _

private theorem up {a b : Bool} {y n : ℕ} (h : b = true → a = true) (hy : if b then y < n else y = n) :
    min (if a then y else n + 1) n = min y n ∧ decide ((if a then y else n + 1) < n) = b ∧
      (if a then (if a then y else n + 1) < n + 1 else (if a then y else n + 1) = n + 1) ∧ decide ((if a then y else n + 1) < n + 1) = a := by
  cases a <;> cases b <;> simp at * <;> omega

private theorem down {a : Bool} {x n : ℕ} (h : if a then x < n + 1 else x = n + 1) :
    (if decide (x < n) then min x n < n else min x n = n) ∧ (if a then min x n else n + 1) = x := by
  cases a <;> simp at * <;> omega

private theorem key {x y : Fin 7 → ℕ} {n v : ℕ} (e : ∀ k, min (x k) n = min (y k) n) (hv : v ≤ n) : lev x v = lev y v := by
  refine ext (lt _ _) (lt _ _) fun k => ?_
  rw [lev_bit, lev_bit, decide_eq_decide]
  have := e k
  omega

private theorem top {n t : ℕ} (ht : t < 2 ^ 7) {x : Fin 7 → ℕ} (hx : x ∈ Y (n + 1) t) : lev x (n + 1) = t := ext (lt _ _) ht fun k => by
  have := ((mem _ _ _).1 hx).1 k
  rw [lev_bit]
  cases h : t.testBit k <;> rw [h] at this <;> simp at * <;> omega

private theorem fib {n s t : ℕ} (hs : s < 2 ^ 7) (ht : t < 2 ^ 7) (h : ∀ k < 7, s.testBit k → t.testBit k) (o : ok s t) :
    ((Y (n + 1) t).filter fun x => lev x n = s).card = (Y n s).card := by
  refine Finset.card_nbij' (fun x k => min (x k) n) (fun y k => if t.testBit k then y k else n + 1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨g, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    have hx := (mem _ _ _).1 g
    refine (mem _ _ _).2 ⟨fun k => ?_, fun v hv => ?_⟩
    · rw [lev_bit]
      exact (down (hx.1 k)).1
    · rw [key (y := x) (n := n) (by simp) hv.le, key (y := x) (n := n) (by simp) hv]
      exact hx.2 v (by omega)
  · intro y hy
    have hy := (mem _ _ _).1 (Finset.mem_coe.1 hy)
    have e (k : Fin 7) := up (h k k.2) (hy.1 k)
    have l : lev (fun k => if t.testBit k then y k else n + 1) n = s := ext (lt _ _) hs fun k => (lev_bit _ _ _).trans (e k).2.1
    have u : lev (fun k => if t.testBit k then y k else n + 1) (n + 1) = t := ext (lt _ _) ht fun k => (lev_bit _ _ _).trans (e k).2.2.2
    refine Finset.mem_filter.2 ⟨(mem _ _ _).2 ⟨fun k => (e k).2.2.1, fun v hv => ?_⟩, l⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [key (y := y) (fun k => (e k).1) hv.le, key (y := y) (fun k => (e k).1) hv]
      exact hy.2 v hv
    · rwa [l, u]
  · intro x hx
    have hx := (mem _ _ _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    exact funext fun k => (down (hx.1 k)).2
  · intro y hy
    have hy := (mem _ _ _).1 (Finset.mem_coe.1 hy)
    refine funext fun k => (up (h k k.2) (hy.1 k)).1.trans (min_eq_left ?_)
    have := hy.1 k
    split_ifs at this <;> omega

private theorem card_Y (n t : ℕ) (ht : t < 2 ^ 7) : (Y n t).card = F n t := by
  induction n generalizing t with
  | zero =>
    change _ = if t = 0 then 1 else 0
    split_ifs with h
    · refine Finset.card_eq_one.2 ⟨0, Finset.ext fun x => ?_⟩
      simp [mem, h, funext_iff]
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => h (ext ht (by norm_num) fun k => ?_))
      have := ((mem _ _ _).1 hx).1 k
      by_contra e
      simp_all
  | succ n ih =>
    rw [F_succ _ rfl, Finset.card_eq_sum_card_fiberwise (f := fun x => lev x n) (t := Finset.range (2 ^ 7)) fun x _ => by simpa using lt x n]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    split_ifs with h o
    · rw [fib hs ht h o, ih s hs]
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx e => o ?_)
      rw [← e, ← top ht hx]
      exact ((mem _ _ _).1 hx).2 n (by omega)
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx e => h fun i hi q => ?_)
      rw [← e, lev_bit x n ⟨i, hi⟩] at q
      rw [← top ht hx, lev_bit x _ ⟨i, hi⟩]
      simp at *
      omega

private theorem full : ∀ k < 7, (127 : ℕ).testBit k = true := by decide

private theorem good_iff (n : ℕ) (x : Fin 7 → Fin (n + 1)) :
    isValid n x ↔ ∀ v < n + 1, ok (lev (fun k => x k) v) (lev (fun k => x k) (v + 1)) := by
  have b (j v : ℕ) (h : j < 7) : (lev (fun k => x k) v).testBit j = decide ((x ⟨j, h⟩ : ℕ) < v) := lev_bit _ v ⟨j, h⟩
  have c (i v : ℕ) (hi : i < 5) : (lev (fun k => x k) v).testBit i ∧ ((lev (fun k => x k) v ^^^ lev (fun k => x k) (v + 1)) >>> 1).testBit i ∧
      ((127 ^^^ lev (fun k => x k) (v + 1)) >>> 2).testBit i ↔ (x ⟨i, by omega⟩ : ℕ) < v ∧ (x ⟨i + 1, by omega⟩ : ℕ) = v ∧ v < (x ⟨i + 2, by omega⟩ : ℕ) := by
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1, Nat.add_comm 2, Nat.testBit_xor, Nat.testBit_xor, full _ (by omega), b i v (by omega), b (i + 1) v (by omega),
      b (i + 1) (v + 1) (by omega), b (i + 2) _ (by omega)]
    simp
    omega
  constructor
  · intro h v _ i hi q
    have := h ⟨i, hi⟩
    have := (c i v hi).1 q
    simp only [Fin.lt_def] at *
    omega
  · intro h i q
    simp only [Fin.lt_def] at q
    exact h (x ⟨i + 1, by omega⟩) (x _).2 i i.2 ((c i _ i.2).2 (by omega))

/-- The count, for n > 0. -/
private noncomputable def b (n : ℕ) : ℤ := F (n + 1) 127

private theorem ab (n : ℕ) : (a (n + 1) : ℤ) = b (n + 1) := by
  rw [b, ← card_Y _ _ (by norm_num), a, if_neg (by omega), Fintype.card_subtype]
  norm_cast
  refine Finset.card_nbij (fun x k => (x k : ℕ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem]
    refine ⟨fun k => ?_, (good_iff _ x).1 (by simpa using hx)⟩
    rw [if_pos (full k k.2)]
    exact (x k).2
  · intro x _ y _ h
    funext k
    exact Fin.ext (congrFun h k)
  · intro y hy
    have hy := (mem _ _ _).1 hy
    have l (k : Fin 7) : y k < n + 1 + 1 := by
      have := hy.1 k
      rwa [if_pos (full k k.2)] at this
    exact ⟨fun k => ⟨y k, l k⟩, by simpa [good_iff] using hy.2, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem rec (n t : ℕ) (ht : t < 2 ^ 7) : (F (n + 8) t - 8 * F (n + 7) t + 28 * F (n + 6) t - 56 * F (n + 5) t + 70 * F (n + 4) t - 56 * F (n + 3) t + 28 * F (n + 2) t - 8 * F (n + 1) t + F n t : ℤ) = 0 := by
  induction n generalizing t with
  | zero => revert t; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1, F_succ _ rfl _ t, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    split_ifs
    · exact ih s (Finset.mem_range.1 hs)
    all_goals simp

private def v : List ℤ := [0, 128, 1791, 11704, 50775, 169884, 474566, 1160616, 2562633]

private theorem v_eq : ∀ n < 9, 0 < n → b n = v[n]! := by
  unfold b
  decide +kernel

private theorem b_rec (m : ℕ) : b (m + 9) = 8 * b (m + 8) - 28 * b (m + 7) + 56 * b (m + 6) - 70 * b (m + 5) + 56 * b (m + 4) - 28 * b (m + 3) + 8 * b (m + 2) - b (m + 1) := by
  have := rec (m + 2) 127 (by norm_num)
  simp only [b, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (b n : ℚ)) * (X ^ 8 - 8 * X ^ 7 + 28 * X ^ 6 - 56 * X ^ 5 + 70 * X ^ 4 - 56 * X ^ 3 + 28 * X ^ 2 - 8 * X + 1) = -X ^ 8 + 8 * X ^ 7 - 28 * X ^ 6 + 60 * X ^ 5 + 123 * X ^ 4 + 960 * X ^ 3 + 767 * X ^ 2 + 128 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, neg_mul, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 9
  · have w (k) (hk : k < 9) : (if k < 1 then 0 else (b k : ℚ)) = ((v[k]! : ℤ) : ℚ) := by
      split_ifs with g
      · rw [show k = 0 by omega]; rfl
      · exact congrArg _ (v_eq k hk (by omega))
    simp only [w _ h, w _ ((Nat.sub_le n _).trans_lt h)]
    clear w
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [b_rec m] <;> ring

private theorem cl (m : ℕ) : (b (m + 1) : ℚ) = (5040 + 40704 * ((m + 1 : ℕ) : ℚ) + 127582 * ((m + 1 : ℕ) : ℚ) ^ 2 + 199213 * ((m + 1 : ℕ) : ℚ) ^ 3 + 169960 * ((m + 1 : ℕ) : ℚ) ^ 4 + 80626 * ((m + 1 : ℕ) : ℚ) ^ 5 + 19978 * ((m + 1 : ℕ) : ℚ) ^ 6 + 2017 * ((m + 1 : ℕ) : ℚ) ^ 7) / 5040 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 8 with h | h
    · rw [v_eq (m + 1) (by omega) (by omega)]
      interval_cases m <;> norm_num [v]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have r := congrArg (Int.cast : ℤ → ℚ) (b_rec k)
      have i (j : ℕ) (hj : j < 8) := ih (k + j) (by omega)
      have i0 := i 0 (by norm_num)
      have i1 := i 1 (by norm_num)
      have i2 := i 2 (by norm_num)
      have i3 := i 3 (by norm_num)
      have i4 := i 4 (by norm_num)
      have i5 := i 5 (by norm_num)
      have i6 := i 6 (by norm_num)
      have i7 := i 7 (by norm_num)
      clear i ih
      push_cast [add_assoc] at *
      norm_num at *
      linear_combination r + (-1) * i0 + (8) * i1 + (-28) * i2 + (56) * i3 + (-70) * i4 + (56) * i5 + (-28) * i6 + (8) * i7

theorem OMA.solution : type_of% @OMA.S_oeis_a200789.main := by
  have e : (mk fun n => (a n : ℚ)) = mk fun n => if n < 1 then 0 else (b n : ℚ) := by
    ext n
    rw [coeff_mk, coeff_mk]
    rcases n with _ | n
    · simp [a]
    · rw [if_neg (by omega), ← ab, Int.cast_natCast]
  refine ⟨?_, fun n h => ?_, fun n h => ?_⟩
  · rw [e]
    linear_combination gf
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have z := b_rec m
    rw [← ab (m + 8), ← ab (m + 7), ← ab (m + 6), ← ab (m + 5), ← ab (m + 4), ← ab (m + 3), ← ab (m + 2), ← ab (m + 1), ← ab (m + 0)] at z
    exact z
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [← cl, ← ab, Int.cast_natCast]
