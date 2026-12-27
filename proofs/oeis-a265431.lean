import OMAStatements.S_oeis_a265431


/-!
A265431: the elementary cellular automaton Rule 188 from a single ON cell. The right edge and the left edge of
the triangle each repeat after 4 rows, moved by 4 (right, left), and every cell between them repeats after 4 rows
in place (still). All three start from finite checks on rows stored as numbers, so no pattern is tabulated. The
row sums then satisfy a linear recurrence (cut, tail); the claimed one follows by induction from its first
values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a265431 PowerSeries

/-- One step of the rule on a whole row stored as one number: right neighbours, left neighbours, centres. -/
private def step1 (a b c : ℕ) : ℕ := (a &&& c) ||| (c ^^^ b)

/-- Cell x of row t is bit x + 70 (correct as long as the edge of the window has no influence). -/
private def G : ℕ → ℕ
  | 0 => 2 ^ 70
  | t + 1 => step1 (G t >>> 1) (G t <<< 1) (G t)

private theorem next (t : ℕ) (x : ℤ) : state 188 (t + 1) x = (188 : ℕ).testBit (4 * (state 188 t (x - 1)).toNat +
    2 * (state 188 t x).toNat + (state 188 t (x + 1)).toNat) := rfl

private theorem G_eq (t : ℕ) (x : ℤ) (h : x.natAbs + t < 70) : state 188 t x = (G t).testBit (x + 70).toNat := by
  induction t generalizing x with
  | zero =>
    rw [G, Nat.testBit_two_pow]
    exact decide_eq_decide.2 (by omega)
  | succ t ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x + 70 = m + 1 := ⟨(x + 70 - 1).toNat, by omega⟩
    rw [next, ih _ (by omega), ih _ (by omega), ih _ (by omega), hm, show x - 1 + 70 = m by omega,
      show x + 1 + 70 = (m + 2 : ℕ) by push_cast; omega, show ((m : ℤ) + 1).toNat = m + 1 by omega]
    simp only [G, step1, Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, show 1 + (m + 1) = m + 2 by omega, Nat.add_sub_cancel, show m + 1 ≥ 1 by omega,
      decide_true, Bool.true_and]
    generalize (G t).testBit m = b, (G t).testBit (m + 1) = c, (G t).testBit (m + 2) = a
    revert a b c
    decide

private theorem outside (t : ℕ) (x : ℤ) (h : t < x.natAbs) : state 188 t x = false := by
  induction t generalizing x with
  | zero => exact decide_eq_false (by omega)
  | succ t ih =>
    rw [next, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    rfl

/-- The right edge repeats after 4 rows, moved by 4: it determines its own next row. -/
private theorem right (t : ℕ) (ht : 6 ≤ t) (x : ℤ) (h : t ≤ x + 5) : state 188 (t + 4) (x + 4) = state 188 t x := by
  induction t, ht using Nat.le_induction generalizing x with
  | base =>
    by_cases o : 6 < x
    · rw [outside _ _ (by omega), outside _ _ (by omega)]
    rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ x ∈ Finset.Icc (-6 : ℤ) 6, 6 ≤ x + 5 →
      (G 10).testBit (x + 4 + 70).toNat = (G 6).testBit (x + 70).toNat) x (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [Nat.add_right_comm, next (_ + _), next t, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega), add_right_comm x 4, add_sub_right_comm]

/-- So does the left edge. -/
private theorem left (t : ℕ) (ht : 6 ≤ t) (x : ℤ) (h : x + t ≤ 5) : state 188 (t + 4) (x - 4) = state 188 t x := by
  induction t, ht using Nat.le_induction generalizing x with
  | base =>
    by_cases o : x < -6
    · rw [outside _ _ (by omega), outside _ _ (by omega)]
    rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ x ∈ Finset.Icc (-6 : ℤ) 6, x + 6 ≤ 5 →
      (G 10).testBit (x - 4 + 70).toNat = (G 6).testBit (x + 70).toNat) x (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [Nat.add_right_comm, next (_ + _), next t, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega), sub_right_comm, sub_add_eq_add_sub]

/-- Between the edges every cell repeats after 4 rows. -/
private theorem still (t : ℕ) (ht : 6 ≤ t) (x : ℤ) (h : 0 ≤ x + t) (k : x + 0 ≤ t) : state 188 (t + 4) x = state 188 t x := by
  induction t using Nat.strong_induction_on generalizing x with | _ t ih
  by_cases l : t < 10
  · rw [G_eq _ _ (by omega), G_eq _ _ (by omega)]
    exact (by decide +kernel : ∀ t ∈ Finset.Ico (6 : ℕ) 10, ∀ x ∈ Finset.Icc (-10 : ℤ) 10, 0 ≤ x + t → x + 0 ≤ t →
      (G (t + 4)).testBit (x + 70).toNat = (G t).testBit (x + 70).toNat) t (by simp; omega) x (by simp; omega) h k
  by_cases p : t < x + 0 + 2
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 4 := ⟨x - 4, by ring⟩
    rw [right _ (by omega) _ (by push_cast at *; omega), right _ (by omega) _ (by push_cast at *; omega)]
    exact ih s (by omega) (by omega) z (by push_cast at *; omega) (by push_cast at *; omega)
  by_cases q : x + t < 0 + 2
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z - 4 := ⟨x + 4, by ring⟩
    rw [left _ (by omega) _ (by push_cast at *; omega), left _ (by omega) _ (by push_cast at *; omega)]
    exact ih s (by omega) (by omega) z (by push_cast at *; omega) (by push_cast at *; omega)
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  push_cast at *
  rw [Nat.add_right_comm, next (_ + _), next s, ih _ (by omega) (by omega) _ (by omega) (by omega),
    ih _ (by omega) (by omega) _ (by omega) (by omega), ih _ (by omega) (by omega) _ (by omega) (by omega)]

/-- The first j cells of row n from the right, read in base 1, and the whole row. -/
private def P (j n : ℕ) : ℤ := ∑ k ∈ Finset.range j, (state 188 n (n - k)).toNat * 1 ^ k
private def S (n : ℕ) : ℤ := P (2 * n + 1) n

/-- The same computed on the numbers G. -/
private def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (2 * n + 1), ((G n).testBit (n + 70 - k)).toNat * 1 ^ k

private theorem S_eq (n : ℕ) (h : 2 * n < 70) : S n = d n := by
  rw [S, P, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ (by omega), show ((n : ℤ) - k + 70).toNat = n + 70 - k by omega]

/-- The last j cells. -/
private def L (j n : ℕ) : ℤ := ∑ k ∈ Finset.range j, (state 188 n (j - 1 - k - n)).toNat * 1 ^ k

private theorem P_per (j n : ℕ) (hj : j ≤ 5) (h : 6 ≤ n) : P j (n + 4) = P j n :=
  Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [← right n h _ (by omega)]
    push_cast
    rw [add_sub_right_comm]

private theorem L_per (j n : ℕ) (hj : j ≤ 5) (h : 6 ≤ n) : L j (n + 4) = L j n :=
  Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [← left n h _ (by omega)]
    push_cast
    rw [sub_sub _ (n : ℤ)]

/-- From row n to row n + 4: new cells appear only next to the two edges. -/
private theorem cut (n : ℕ) (h : 6 ≤ n) : S (n + 4) = 1 * S n + (P 4 n - 1 * P 0 n) +
    1 * 1 ^ (2 * n + 1 - 0) * (L 4 n - L 0 n) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = 0 + m + 0 := ⟨2 * n + 1 - 0 - 0, by omega⟩
  have e : ∑ i ∈ Finset.range m, ((state 188 (n + 4) ((n + 4 : ℕ) - (4 + i : ℕ))).toNat : ℤ) * 1 ^ (4 + i) =
      1 * ∑ i ∈ Finset.range m, ((state 188 n (n - (0 + i : ℕ))).toNat : ℤ) * 1 ^ (0 + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← still n h _ (by push_cast; omega) (by push_cast; omega),
      show ((n + 4 : ℕ) : ℤ) - (4 + i : ℕ) = n - (0 + i : ℕ) by push_cast; ring]
    ring
  have f (u j c : ℕ) (hu : 2 * u + 1 = c + j) : ∑ i ∈ Finset.range j, ((state 188 u (u - (c + i : ℕ))).toNat : ℤ) * 1 ^ (c + i) =
      1 ^ c * L j u := by
    rw [L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (u : ℤ) - (c + i : ℕ) = j - 1 - i - u by push_cast; omega]
    ring
  rw [← P_per 4 _ (by norm_num) h, ← L_per 4 _ (by norm_num) h, S, S, hm, show 2 * (n + 4) + 1 = 4 + m + 4 by omega]
  simp only [P, Finset.sum_range_add _ (_ + _), Finset.sum_range_add _ _ m]
  rw [e, f _ 4 (4 + m) (by omega), f _ 0 (0 + m) hm, show 0 + m + 0 - 0 = 0 + m by omega]
  ring

private theorem tail (n : ℕ) (h : 6 ≤ n) : S (n + 8) = 2 * S (n + 4) - S n := by
  have a := cut n h
  have b := cut (n + 4) (by omega)
  rw [show 2 * (n + 4) + 1 - 0 = 2 * n + 1 - 0 + 8 by omega, P_per 4 n (by norm_num) h,
    P_per 0 n (by norm_num) h, L_per 4 n (by norm_num) h, L_per 0 n (by norm_num) h] at b
  linear_combination b - a

private theorem recS (m : ℕ) : S (m + 5) - S (m + 4) - S (m + 1) + S (m) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 14
  · repeat rw [S_eq _ (by omega)]
    clear ih
    revert m
    decide +kernel
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    have i0 := ih (l + 10) (by omega)
    have i1 := ih (l + 6) (by omega)
    have t5 := tail (l + 11) (by omega)
    have t4 := tail (l + 10) (by omega)
    have t1 := tail (l + 7) (by omega)
    have t0 := tail (l + 6) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    linear_combination 2 * i0 - i1 + (t5 - t4 - t1 + t0)

private theorem row (n : ℕ) : (offCount (state 188 n) n : ℤ) = 2 * n + 1 - S n := by
  have : ∑ k ∈ Finset.range (2 * n + 1), (1 : ℤ) = 2 * n + 1 := by simp
  rw [offCount, S, P, ← this, ← Finset.sum_sub_distrib]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by cases state 188 n (n - k) <;> simp

private theorem a_succ (n : ℕ) : (a (n + 1) : ℤ) = a n + (2 * (n + 1) + 1 - S (n + 1)) := by
  rw [a, Finset.sum_range_succ, ← a]
  push_cast [row]
  ring

private def v (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (2 * k + 1 - d k)

private theorem a_eq (n : ℕ) (h : n < 21) : (a n : ℤ) = v n := by
  rw [a]
  push_cast [row]
  exact Finset.sum_congr rfl fun k hk => by rw [S_eq _ (by have := Finset.mem_range.1 hk; omega)]

private theorem rec (m : ℕ) : (a (m + 6) : ℤ) = 2 * a (m + 5) - a (m + 4) + a (m + 2) - 2 * a (m + 1) + a (m) := by
  have h0 := a_succ (m)
  have h1 := a_succ (m + 1)
  have h4 := a_succ (m + 4)
  have h5 := a_succ (m + 5)
  have r := recS (m + 1)
  push_cast at *
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination h5 - h4 - h1 + h0 - r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => (a n : ℚ)) * (-X ^ 6 + 2 * X ^ 5 - X ^ 4 + X ^ 2 - 2 * X + 1) = 2 * X ^ 4 + 2 * X ^ 2 + X := by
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
  · simp only [a_eq _ (show n < 21 by omega), a_eq _ (show n - _ < 21 by omega)]
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    rw [rec m]
    push_cast
    simp <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a265431.main := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with | _ n ih
    by_cases l : n < 6
    · rw [← Int.cast_natCast (a n), a_eq n (by omega), (by decide +kernel : ∀ n < 6, v n = [0, 1, 4, 7, 12, 18][n]!) n l]
      clear ih
      interval_cases n <;> norm_num [pow_succ, Complex.ext_iff]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
      have r : (a (m + 6) : ℂ) = 2 * (a (m + 5) : ℂ) - (a (m + 4) : ℂ) + (a (m + 2) : ℂ) - 2 * (a (m + 1) : ℂ) + (a (m) : ℂ) := by
        have := congrArg (Int.cast : ℤ → ℂ) (rec m)
        push_cast at this
        linear_combination this
      rw [r, ih (m + 5) (by omega), ih (m + 4) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      ring_nf
      rw [show Complex.I ^ 5 = Complex.I by simp [pow_succ], show Complex.I ^ 6 = -1 by simp [pow_succ]]
      simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
      ring
  · rw [A, eq_mul_inv_iff_mul_eq (by simp)]
    linear_combination gf
