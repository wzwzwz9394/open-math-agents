import OMAStatements.S_oeis_a207702


/-!
A207702: 0/1 arrays with n rows and 7 columns avoiding two patterns along the rows and two down the columns.
The allowed rows are listed as numbers (L), and the arrays are built row by row: the number of ways to go on only
depends on the last two rows (G, count). That count is linear in the previous one, so the recurrence only needs
one finite check, over all pairs of last rows (rec); the claimed one and the generating function follow from it.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a207702 PowerSeries

/-- A row m, read in binary, followed by the positions of its zeros. -/
private def code (m : ℕ) : ℕ := m + 2 ^ 7 * (2 ^ 7 - 1 - m)

/-- The codes of the rows without horizontal pattern. -/
private def L : List ℕ := [13081, 12827, 12700, 12573, 12446, 12319, 9779, 9398, 9271, 9017, 8763, 8636, 8509, 8382, 8255, 6604, 6477, 6350, 6223, 4953, 4699, 4572, 4445, 4318, 4191, 3302, 3175, 2540, 2413, 2286, 2159, 1651, 1270, 1143, 889, 635, 508, 381, 254, 127]

/-- No vertical pattern in three rows, given by their codes; the code 0 stands for a row outside the array. -/
private def ok (p q r : ℕ) : Prop := (p >>> 7) &&& (q >>> 7) &&& r &&& 127 = 0 ∧ p &&& q &&& (r >>> 7) &&& 127 = 0

private instance (p q r : ℕ) : Decidable (ok p q r) := by
  unfold ok
  infer_instance

/-- The number of ways to add n rows below the rows p and q. -/
private noncomputable def G (n : ℕ) : ℕ → ℕ → ℕ :=
  n.rec (fun _ _ => 1) fun _ f p q => (L.map fun r => (if ok p q r then 1 else 0) * f q r).sum

/-- The number whose binary digits are the row x. -/
private def m (x : Fin 7 → Fin 2) : ℕ := Nat.ofBits fun j => x j = 1

private def H (m : ℕ) : Prop := ∀ j < 5, (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, false, false) ∧ (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, true, false)

private instance (m : ℕ) : Decidable (H m) := by
  unfold H
  infer_instance

private theorem m_lt (x : Fin 7 → Fin 2) : m x < 2 ^ 7 := Nat.ofBits_lt_two_pow _

private theorem bits : ∀ m < 2 ^ 7, ∀ j < 7, (code m).testBit j = m.testBit j ∧ (code m).testBit (7 + j) = !m.testBit j := by decide +kernel

private theorem sum_row (g : ℕ → ℕ) : ∑ x : Fin 7 → Fin 2, (if H (m x) then g (code (m x)) else 0) = (L.map g).sum := by
  have h1 : ∀ m < 2 ^ 7, H m → code m ∈ L := by decide +kernel
  have h2 : ∀ u ∈ L, code (u % 2 ^ 7) = u ∧ H (u % 2 ^ 7) := by decide +kernel
  have e (u : ℕ) : m (fun j => if u.testBit j then 1 else 0) = u % 2 ^ 7 := Nat.eq_of_testBit_eq fun j => by
    rw [m, Nat.testBit_ofBits, Nat.testBit_mod_two_pow]
    by_cases h : j < 7 <;> simp [h]
  rw [← Finset.sum_filter, ← List.sum_toFinset g (by decide)]
  refine Finset.sum_bij' (fun x _ => code (m x)) (fun u _ j => if u.testBit j then 1 else 0) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · exact fun x hx => List.mem_toFinset.2 (h1 _ (m_lt x) (Finset.mem_filter.1 hx).2)
  · exact fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e]; exact (h2 u (List.mem_toFinset.1 hu)).2⟩
  · refine fun x _ => funext fun j => ?_
    rw [(bits _ (m_lt x) j j.2).1, m, Nat.testBit_ofBits_lt _ _ j.2]
    rcases Fin.exists_fin_two.1 ⟨x j, rfl⟩ with h | h <;> simp [h]
  · intro u hu
    rw [e, (h2 u (List.mem_toFinset.1 hu)).1]

/-- The codes of p, q and the rows of x. -/
private def s {n : ℕ} (p q : ℕ) (x : Fin n → Fin 7 → Fin 2) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | i + 2 => if h : i < n then code (m (x ⟨i, h⟩)) else 0

private theorem count (n p q : ℕ) : ((Finset.univ : Finset (Fin n → Fin 7 → Fin 2)).filter fun x => (∀ i, H (m (x i))) ∧
    ∀ i < n, ok (s p q x i) (s p q x (i + 1)) (s p q x (i + 2))).card = G n p q := by
  induction n generalizing p q with
  | zero => simp [G]
  | succ n ih =>
    change _ = (L.map fun r => (if ok p q r then 1 else 0) * G n q r).sum
    rw [← sum_row, Finset.card_filter, ← (Fin.consEquiv fun _ => Fin 7 → Fin 2).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have t (y : Fin n → Fin 7 → Fin 2) (i : ℕ) : s p q (Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) (i + 1) = s q (code (m r)) y i := by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · by_cases h : i < n
        · simp only [s, h, Nat.add_lt_add_right h 1, dif_pos]; rfl
        · simp only [s, h, show ¬ i + 1 < n + 1 by omega, dif_neg, not_false_eq_true]
    rw [← ih, Finset.card_filter]
    have u (y : Fin n → Fin 7 → Fin 2) : ((∀ i, H (m ((Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) i))) ∧
        ∀ i < n + 1, ok (s p q (Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) i) (s p q (Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) (i + 1))
          (s p q (Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) (i + 2))) ↔ (H (m r) ∧ ok p q (code (m r))) ∧ (∀ i, H (m (y i))) ∧
        ∀ i < n, ok (s q (code (m r)) y i) (s q (code (m r)) y (i + 1)) (s q (code (m r)) y (i + 2)) := by
      rw [Fin.forall_fin_succ, Nat.forall_lt_succ_left]
      simp only [t, show ∀ i, i + 1 + 2 = i + 2 + 1 from fun _ => rfl]
      exact and_and_and_comm
    refine (Finset.sum_congr rfl fun y _ => if_congr (u y) rfl rfl).trans ?_
    by_cases h : H (m r) <;> by_cases o : ok p q (code (m r)) <;> simp [h, o]

private theorem and0 (a b d : ℕ) : a &&& b &&& d &&& 127 = 0 ↔ ∀ j < 7, ¬(a.testBit j ∧ b.testBit j ∧ d.testBit j) := by
  have e (j : ℕ) : (a &&& b &&& d &&& 127).testBit j = (((a.testBit j && b.testBit j) && d.testBit j) && decide (j < 7)) := by
    rw [show 127 = 2 ^ 7 - 1 by rfl, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  constructor
  · intro h j hj k
    have := e j
    simp [h, hj, k] at this
  · refine fun h => Nat.eq_of_testBit_eq fun j => ?_
    rw [e, Nat.zero_testBit]
    by_cases hj : j < 7
    · have := h j hj
      simp_all
    · simp [hj]

private theorem get_eq {n : ℕ} (x : Fin n → Fin 7 → Fin 2) {i j : ℕ} (hi : i < n) (hj : j < 7) :
    get x i j = ((m (x ⟨i, hi⟩)).testBit j).toNat := by
  rw [OMA.S_oeis_a207702.get, dif_pos ⟨hi, hj⟩, m, Nat.testBit_ofBits_lt _ _ hj]
  rcases Fin.exists_fin_two.1 ⟨x ⟨i, hi⟩ ⟨j, hj⟩, rfl⟩ with h | h <;> simp [h]

private theorem a_eq (n : ℕ) : a n = G n 0 0 := by
  rw [← count, a]
  refine congrArg (fun k : ℕ => (k : ℤ)) (congrArg _ (Finset.filter_congr fun x _ => ?_))
  rw [avoids, decide_eq_true_iff]
  refine and_congr ⟨fun h i j hj => ?_, fun h i hi j hj => ?_⟩ ⟨fun h i hi => ?_, fun h i hi j hj => ?_⟩
  · have := h i i.2 j hj
    rw [get_eq x i.2 (by omega), get_eq x i.2 (by omega), get_eq x i.2 (by omega)] at this
    revert this
    generalize Nat.testBit _ _ = a, Nat.testBit _ (j + 1) = b, Nat.testBit _ (j + 2) = c
    revert a b c
    decide
  · have := h ⟨i, hi⟩ j hj
    rw [get_eq x hi (by omega), get_eq x hi (by omega), get_eq x hi (by omega)]
    revert this
    generalize Nat.testBit _ j = a, Nat.testBit _ (j + 1) = b, Nat.testBit _ (j + 2) = c
    revert a b c
    decide
  · rcases i with _ | _ | i
    · simp [ok, s]
    · simp [ok, s]
    · simp only [s, show i < n by omega, show i + 1 < n by omega, hi, dif_pos, ok, and0, ← forall₂_and]
      intro j hj
      have := h i (by omega) j hj
      rw [get_eq x (by omega) hj, get_eq x (by omega) hj, get_eq x hi hj] at this
      simp only [Nat.testBit_shiftRight, bits _ (m_lt _) j hj]
      revert this
      generalize Nat.testBit _ _ = a, Nat.testBit (m (x ⟨i + 1, _⟩)) _ = b, Nat.testBit (m (x ⟨i + 2, _⟩)) _ = c
      revert a b c
      decide
  · have := h (i + 2) (by omega)
    simp only [s, show i < n by omega, show i + 1 < n by omega, show i + 2 < n by omega, dif_pos, ok, and0, ← forall₂_and] at this
    have := this j hj
    rw [get_eq x (by omega) hj, get_eq x (by omega) hj, get_eq x (by omega) hj]
    simp only [Nat.testBit_shiftRight, bits _ (m_lt _) j hj] at this
    revert this
    generalize Nat.testBit _ _ = a, Nat.testBit (m (x ⟨i + 1, _⟩)) _ = b, Nat.testBit (m (x ⟨i + 2, _⟩)) _ = c
    revert a b c
    decide

private theorem G_succ (n p q : ℕ) : (G (n + 1) p q : ℤ) = ∑ r ∈ L.toFinset, (if ok p q r then 1 else 0) * (G n q r : ℤ) := by
  rw [List.sum_toFinset _ (by decide)]
  change (((L.map fun r => (if ok p q r then 1 else 0) * G n q r).sum : ℕ) : ℤ) = _
  rw [Nat.cast_list_sum, List.map_map]
  congr 2
  funext r
  simp

set_option maxHeartbeats 2000000 in
private theorem rec (n : ℕ) : ∀ p ∈ 0 :: L, ∀ q ∈ 0 :: L, (G (n + 9) p q - 8 * G (n + 8) p q + 28 * G (n + 7) p q - 56 * G (n + 6) p q + 70 * G (n + 5) p q - 56 * G (n + 4) p q + 28 * G (n + 3) p q - 8 * G (n + 2) p q + G (n + 1) p q : ℤ) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro p _ q hq
    simp only [add_right_comm n 1, G_succ _ p q, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    linear_combination (if ok p q r then 1 else 0) * ih q hq r (List.mem_cons_of_mem _ (List.mem_toFinset.1 hr))

private def v : List ℤ := [0, 40, 1600, 13230, 61254, 206910, 571350, 1369900, 2956980]

private theorem v_eq : ∀ n < 9, 0 < n → (G n 0 0 : ℤ) = v[n]! := by decide +kernel

private theorem a_rec (m : ℕ) : a (m + 9) = 8 * a (m + 8) - 28 * a (m + 7) + 56 * a (m + 6) - 70 * a (m + 5) + 56 * a (m + 4) - 28 * a (m + 3) + 8 * a (m + 2) - a (m + 1) := by
  have := rec m 0 (by simp) 0 (by simp)
  simp only [a_eq, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (X ^ 8 - 8 * X ^ 7 + 28 * X ^ 6 - 56 * X ^ 5 + 70 * X ^ 4 - 56 * X ^ 3 + 28 * X ^ 2 - 8 * X + 1) = -24 * X ^ 7 + 62 * X ^ 6 + 518 * X ^ 5 - 2026 * X ^ 4 + 1550 * X ^ 3 + 1280 * X ^ 2 + 40 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, neg_mul, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 9
  · have w (k) (hk : k < 9) : (if k < 1 then 0 else (a k : ℚ)) = ((v[k]! : ℤ) : ℚ) := by
      split_ifs with g
      · rw [show k = 0 by omega]; rfl
      · exact congrArg _ ((a_eq k).trans (v_eq k hk (by omega)))
    simp only [w _ h, w _ ((Nat.sub_le n _).trans_lt h)]
    clear w
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [a_rec m] <;> ring

private theorem cl (m : ℕ) : (a (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (162 - 327 * ((m + 1 : ℕ) : ℚ) - 881 * ((m + 1 : ℕ) : ℚ) ^ 2 + 1296 * ((m + 1 : ℕ) : ℚ) ^ 3 + 997 * ((m + 1 : ℕ) : ℚ) ^ 4 + 183 * ((m + 1 : ℕ) : ℚ) ^ 5 + 10 * ((m + 1 : ℕ) : ℚ) ^ 6) / 36 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 8 with h | h
    · rw [a_eq, v_eq (m + 1) (by omega) (by omega)]
      interval_cases m <;> norm_num [v]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have r := congrArg (Int.cast : ℤ → ℚ) (a_rec k)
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

theorem OMA.solution : type_of% @OMA.S_oeis_a207702.main := by
  refine ⟨?_, ?_⟩
  · linear_combination gf
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact cl m
