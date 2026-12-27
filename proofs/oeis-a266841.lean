import OMAStatements.S_oeis_a266841


/-!
A266841: the elementary cellular automaton Rule 69 from a single ON cell. The right edge and the left edge of
the triangle each repeat after 2 rows, moved by 2 (right, left), and every cell between them repeats after 2 rows
in place (still). All three start from finite checks on rows stored as numbers, so no pattern is tabulated. The
row sums then satisfy a linear recurrence (cut, tail); the claimed one follows by induction from its first
values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a266841 PowerSeries

/-- All cells of the window ON. -/
private def M : ℕ := 2 ^ 141 - 1

/-- One step of the rule on a whole row stored as one number: right neighbours, left neighbours, centres. -/
private def step1 (a b c : ℕ) : ℕ := a ^^^ (a ||| (c ||| (b ^^^ M)))

/-- Cell x of row t is bit x + 70 (correct as long as the edge of the window has no influence). -/
private def G : ℕ → ℕ
  | 0 => 2 ^ 70
  | t + 1 => step1 (G t >>> 1) (G t <<< 1) (G t)

private theorem next (t : ℕ) (x : ℤ) : state 69 (t + 1) x = (69 : ℕ).testBit (4 * (state 69 t (x - 1)).toNat +
    2 * (state 69 t x).toNat + (state 69 t (x + 1)).toNat) := rfl

private theorem G_eq (t : ℕ) (x : ℤ) (h : x.natAbs + t < 70) : state 69 t x = (G t).testBit (x + 70).toNat := by
  induction t generalizing x with
  | zero =>
    rw [G, Nat.testBit_two_pow]
    exact decide_eq_decide.2 (by omega)
  | succ t ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x + 70 = m + 1 := ⟨(x + 70 - 1).toNat, by omega⟩
    have hM : M.testBit (m + 1) = true := by rw [M, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [next, ih _ (by omega), ih _ (by omega), ih _ (by omega), hm, show x - 1 + 70 = m by omega,
      show x + 1 + 70 = (m + 2 : ℕ) by push_cast; omega, show ((m : ℤ) + 1).toNat = m + 1 by omega]
    simp only [G, step1, Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, show 1 + (m + 1) = m + 2 by omega, Nat.add_sub_cancel, show m + 1 ≥ 1 by omega,
      decide_true, Bool.true_and, hM]
    generalize (G t).testBit m = b, (G t).testBit (m + 1) = c, (G t).testBit (m + 2) = a
    revert a b c
    decide

private theorem outside (t : ℕ) (x : ℤ) (h : t < x.natAbs) : state 69 t x = (decide (t % 2 = 1)) := by
  induction t generalizing x with
  | zero => exact decide_eq_false (by omega)
  | succ t ih =>
    rw [next, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod] <;> decide

/-- The right edge repeats after 2 rows, moved by 2: it determines its own next row. -/
private theorem right (t : ℕ) (ht : 4 ≤ t) (x : ℤ) (h : t ≤ x + 3) : state 69 (t + 2) (x + 2) = state 69 t x := by
  induction t, ht using Nat.le_induction generalizing x with
  | base =>
    by_cases o : 4 < x
    · rw [outside _ _ (by omega), outside _ _ (by omega)]
    rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ x ∈ Finset.Icc (-4 : ℤ) 4, 4 ≤ x + 3 →
      (G 6).testBit (x + 2 + 70).toNat = (G 4).testBit (x + 70).toNat) x (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [Nat.add_right_comm, next (_ + _), next t, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega), add_right_comm x 2, add_sub_right_comm]

/-- So does the left edge. -/
private theorem left (t : ℕ) (ht : 4 ≤ t) (x : ℤ) (h : x + t ≤ 3) : state 69 (t + 2) (x - 2) = state 69 t x := by
  induction t, ht using Nat.le_induction generalizing x with
  | base =>
    by_cases o : x < -4
    · rw [outside _ _ (by omega), outside _ _ (by omega)]
    rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ x ∈ Finset.Icc (-4 : ℤ) 4, x + 4 ≤ 3 →
      (G 6).testBit (x - 2 + 70).toNat = (G 4).testBit (x + 70).toNat) x (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [Nat.add_right_comm, next (_ + _), next t, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega), sub_right_comm, sub_add_eq_add_sub]

/-- Between the edges every cell repeats after 2 rows. -/
private theorem still (t : ℕ) (ht : 4 ≤ t) (x : ℤ) (h : 0 ≤ x + t) (k : x + 0 ≤ t) : state 69 (t + 2) x = state 69 t x := by
  induction t using Nat.strong_induction_on generalizing x with | _ t ih
  by_cases l : t < 6
  · rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ t ∈ Finset.Ico (4 : ℕ) 6, ∀ x ∈ Finset.Icc (-6 : ℤ) 6, 0 ≤ x + t → x + 0 ≤ t →
      (G (t + 2)).testBit (x + 70).toNat = (G t).testBit (x + 70).toNat) t (by simp; omega) x (by simp; omega) h k
  by_cases p : t < x + 0 + 2
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by ring⟩
    rw [right _ (by omega) _ (by push_cast at *; omega), right _ (by omega) _ (by push_cast at *; omega)]
    exact ih s (by omega) (by omega) z (by push_cast at *; omega) (by push_cast at *; omega)
  by_cases q : x + t < 0 + 2
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z - 2 := ⟨x + 2, by ring⟩
    rw [left _ (by omega) _ (by push_cast at *; omega), left _ (by omega) _ (by push_cast at *; omega)]
    exact ih s (by omega) (by omega) z (by push_cast at *; omega) (by push_cast at *; omega)
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  push_cast at *
  rw [Nat.add_right_comm, next (_ + _), next s, ih _ (by omega) (by omega) _ (by omega) (by omega),
    ih _ (by omega) (by omega) _ (by omega) (by omega), ih _ (by omega) (by omega) _ (by omega) (by omega)]

/-- The first j cells of row n from the right, read in base 10, and the whole row. -/
private def P (j n : ℕ) : ℤ := ∑ k ∈ Finset.range j, (state 69 n (n - k)).toNat * 10 ^ k
private def S (n : ℕ) : ℤ := P (2 * n + 1) n

/-- The same computed on the numbers G. -/
private def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (2 * n + 1), ((G n).testBit (n + 70 - k)).toNat * 10 ^ k

private theorem S_eq (n : ℕ) (h : 2 * n < 70) : S n = d n := by
  rw [S, P, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ (by omega), show ((n : ℤ) - k + 70).toNat = n + 70 - k by omega]

/-- The last j cells. -/
private def L (j n : ℕ) : ℤ := ∑ k ∈ Finset.range j, (state 69 n (j - 1 - k - n)).toNat * 10 ^ k

private theorem P_per (j n : ℕ) (hj : j ≤ 3) (h : 4 ≤ n) : P j (n + 2) = P j n :=
  Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [← right n h _ (by omega)]
    push_cast
    rw [add_sub_right_comm]

private theorem L_per (j n : ℕ) (hj : j ≤ 3) (h : 4 ≤ n) : L j (n + 2) = L j n :=
  Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [← left n h _ (by omega)]
    push_cast
    rw [sub_sub _ (n : ℤ)]

/-- From row n to row n + 2: new cells appear only next to the two edges. -/
private theorem cut (n : ℕ) (h : 4 ≤ n) : S (n + 2) = 100 * S n + (P 2 n - 100 * P 0 n) +
    100 * 10 ^ (2 * n + 1 - 0) * (L 2 n - L 0 n) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = 0 + m + 0 := ⟨2 * n + 1 - 0 - 0, by omega⟩
  have e : ∑ i ∈ Finset.range m, ((state 69 (n + 2) ((n + 2 : ℕ) - (2 + i : ℕ))).toNat : ℤ) * 10 ^ (2 + i) =
      100 * ∑ i ∈ Finset.range m, ((state 69 n (n - (0 + i : ℕ))).toNat : ℤ) * 10 ^ (0 + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← still n h _ (by push_cast; omega) (by push_cast; omega),
      show ((n + 2 : ℕ) : ℤ) - (2 + i : ℕ) = n - (0 + i : ℕ) by push_cast; ring]
    ring
  have f (u j c : ℕ) (hu : 2 * u + 1 = c + j) : ∑ i ∈ Finset.range j, ((state 69 u (u - (c + i : ℕ))).toNat : ℤ) * 10 ^ (c + i) =
      10 ^ c * L j u := by
    rw [L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (u : ℤ) - (c + i : ℕ) = j - 1 - i - u by push_cast; omega]
    ring
  rw [← P_per 2 _ (by norm_num) h, ← L_per 2 _ (by norm_num) h, S, S, hm, show 2 * (n + 2) + 1 = 2 + m + 2 by omega]
  simp only [P, Finset.sum_range_add _ (_ + _), Finset.sum_range_add _ _ m]
  rw [e, f _ 2 (2 + m) (by omega), f _ 0 (0 + m) hm, show 0 + m + 0 - 0 = 0 + m by omega]
  ring

private theorem tail (n : ℕ) (h : 4 ≤ n) : S (n + 6) = 100 * S (n + 4) + 10001 * (S (n + 4) - 100 * S (n + 2)) - 10000 * (S (n + 2) - 100 * S n) := by
  have a := cut n h
  have b := cut (n + 2) (by omega)
  rw [show 2 * (n + 2) + 1 - 0 = 2 * n + 1 - 0 + 4 by omega, P_per 2 n (by norm_num) h,
    P_per 0 n (by norm_num) h, L_per 2 n (by norm_num) h, L_per 0 n (by norm_num) h] at b
  have c := cut (n + 2 + 2) (by omega)
  rw [show 2 * (n + 2 + 2) + 1 - 0 = 2 * n + 1 - 0 + 2 * 4 by omega, P_per 2 _ (by norm_num) (by omega),
    P_per 2 n (by norm_num) h, P_per 0 _ (by norm_num) (by omega), P_per 0 n (by norm_num) h,
    L_per 2 _ (by norm_num) (by omega), L_per 2 n (by norm_num) h, L_per 0 _ (by norm_num) (by omega), L_per 0 n (by norm_num) h] at c
  linear_combination c - 10001 * b + 10000 * a

private theorem recS (m : ℕ) : S (m + 6) - 10101 * S (m + 4) + 1010100 * S (m + 2) - 1000000 * S (m) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 10
  · repeat rw [S_eq _ (by omega)]
    clear ih
    revert m
    decide +kernel
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    have i0 := ih (l + 8) (by omega)
    have i1 := ih (l + 6) (by omega)
    have i2 := ih (l + 4) (by omega)
    have t6 := tail (l + 10) (by omega)
    have t4 := tail (l + 8) (by omega)
    have t2 := tail (l + 6) (by omega)
    have t0 := tail (l + 4) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    linear_combination 10101 * i0 - 1010100 * i1 + 1000000 * i2 + (t6 - 10101 * t4 + 1010100 * t2 - 1000000 * t0)

private theorem a_S (n : ℕ) : (a n : ℤ) = S n := by
  rw [a, rowDigits]
  simp [S, P]

private def v (n : ℕ) : ℤ := d n

private theorem a_eq (n : ℕ) (h : n < 18) : (a n : ℤ) = v n := by rw [a_S, S_eq _ (by omega), v]

private theorem rec (m : ℕ) : (a (m + 6) : ℤ) = 10101 * a (m + 4) - 1010100 * a (m + 2) + 1000000 * a (m) := by
  have r := recS m
  simp only [a_S]
  push_cast
  linear_combination r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => (a n : ℚ)) * (-1000000 * X ^ 6 + 1010100 * X ^ 4 - 10101 * X ^ 2 + 1) = -110000 * X ^ 5 + X ^ 3 - X ^ 2 + 10 * X + 1 := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  have c (n : ℕ) : (a n : ℚ) = ((a n : ℤ) : ℚ) := by norm_cast
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, neg_mul, map_neg, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one, c]
  by_cases h : n < 6
  · simp only [a_eq _ (show n < 18 by omega), a_eq _ (show n - _ < 18 by omega)]
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    rw [rec m]
    push_cast
    simp <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · rw [A, eq_mul_inv_iff_mul_eq (by simp)]
    linear_combination gf
  · intro n
    induction n using Nat.strong_induction_on with | _ n ih
    intro h
    by_cases l : n < 6
    · rw [← Int.cast_natCast (a n), a_eq n (by omega), (by decide +kernel : ∀ n < 6, v n = [1, 10, 10100, 101011, 101010000, 1010101111][n]!) n l]
      clear ih
      interval_cases n <;> simp_all +decide <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
      have r : (a (m + 6) : ℚ) = 10101 * (a (m + 4) : ℚ) - 1010100 * (a (m + 2) : ℚ) + 1000000 * (a (m) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) (rec m)
        push_cast at this
        linear_combination this
      rw [r, ih (m + 4) (by omega) (by rw [Nat.odd_iff] at *; omega), ih (m + 2) (by omega) (by rw [Nat.odd_iff] at *; omega), ih m (by omega) (by rw [Nat.odd_iff] at *; omega)]
      simp only [show (m + 6) / 2 = m / 2 + 3 by omega, show (m + 4) / 2 = m / 2 + 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega]
      ring
  · intro n
    induction n using Nat.strong_induction_on with | _ n ih
    intro h
    by_cases l : n < 6
    · rw [← Int.cast_natCast (a n), a_eq n (by omega), (by decide +kernel : ∀ n < 6, v n = [1, 10, 10100, 101011, 101010000, 1010101111][n]!) n l]
      clear ih
      interval_cases n <;> simp_all +decide <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
      have r : (a (m + 6) : ℚ) = 10101 * (a (m + 4) : ℚ) - 1010100 * (a (m + 2) : ℚ) + 1000000 * (a (m) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) (rec m)
        push_cast at this
        linear_combination this
      rw [r, ih (m + 4) (by omega) (by rw [Nat.even_iff] at *; omega), ih (m + 2) (by omega) (by rw [Nat.even_iff] at *; omega), ih m (by omega) (by rw [Nat.even_iff] at *; omega)]
      ring
