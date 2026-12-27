import OMAStatements.S_oeis_a321966

open OMA.S_oeis_a321966 Polynomial Finset

namespace A321966Proof

/-! ### Part 1: Explicit coefficient formula and equivalence with the differential recurrence -/

private noncomputable def b (j n : ℕ) : ℝ :=
  ((n + 2 * j).factorial : ℝ) / ((2 * j).factorial : ℝ)

private lemma b0 (n : ℕ) : b 0 n = (n.factorial : ℝ) := by
  simp [b]

private lemma bn (j : ℕ) : b j 0 = 1 := by
  unfold b
  have hne : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hne]

private lemma bs (j n : ℕ) : b j (n + 1) = ((n + 1 + 2 * j : ℕ) : ℝ) * b j n := by
  unfold b
  have heq : n + 1 + 2 * j = (n + 2 * j) + 1 := by omega
  rw [heq, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]

private lemma bs0 (m : ℕ) :
    b 0 (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b 0 (m + 1) +
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b 0 m = 0 := by
  rw [b0, b0, b0]
  have h1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have h2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [h2, h1]
  ring

private lemma bs1 (j m : ℕ) :
    b (j + 1) (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b (j + 1) (m + 1) +
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b (j + 1) m = b j (m + 2) := by
  have h1 : b (j + 1) (m + 1) = ((m + 1 + 2 * (j + 1) : ℕ) : ℝ) * b (j + 1) m := bs (j + 1) m
  have h2 : b (j + 1) (m + 2) = ((m + 2 + 2 * (j + 1) : ℕ) : ℝ) * b (j + 1) (m + 1) :=
    bs (j + 1) (m + 1)
  rw [h2, h1]
  have hfac : (((2 * (j + 1)).factorial : ℝ)) =
      ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
    have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2j, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hnum : b (j + 1) m = b j (m + 2) / (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) := by
    unfold b
    have hidx : m + 2 * (j + 1) = m + 2 + 2 * j := by omega
    rw [hidx, hfac]
    field_simp
  rw [hnum]
  have hne1 : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  push_cast
  ring

private lemma bf (j m : ℕ) :
    b j (m + 3) - 3 * ((m + 2 : ℕ) : ℝ) * b j (m + 2) +
      3 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j (m + 1) -
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * b j m =
    ((2 * j + 1 : ℕ) : ℝ) *
      (b j (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b j (m + 1) +
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j m) := by
  have h1 : b j (m + 1) = ((m + 1 + 2 * j : ℕ) : ℝ) * b j m := bs j m
  have h2 : b j (m + 2) = ((m + 2 + 2 * j : ℕ) : ℝ) * b j (m + 1) := bs j (m + 1)
  have h3 : b j (m + 3) = ((m + 3 + 2 * j : ℕ) : ℝ) * b j (m + 2) := bs j (m + 2)
  rw [h3, h2, h1]
  push_cast
  ring

private noncomputable def c (n k : ℕ) : ℝ :=
  (∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * b j n) /
    ((2 : ℝ) ^ k * (k.factorial : ℝ))

private lemma c00 : c 0 0 = 1 := by
  simp [c, bn]

private lemma c0s (k : ℕ) : c 0 (k + 1) = 0 := by
  unfold c
  suffices h : (∑ j ∈ range (k + 2),
      (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j 0) = 0 by
    rw [h, zero_div]
  have h1 : ∀ j ∈ range (k + 2),
      (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j 0 =
        (1 : ℝ) ^ j * (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) := by
    intro j _
    rw [bn, one_pow, one_mul, mul_one]
  rw [sum_congr rfl h1, ← add_pow (1 : ℝ) (-1 : ℝ) (k + 1)]
  norm_num

private lemma cz (n : ℕ) : c (n + 1) 0 = ((n + 1 : ℕ) : ℝ) * c n 0 := by
  simp [c, bs]

private lemma cs (n k : ℕ) :
    c (n + 1) (k + 1) = ((n + 1 + 2 * (k + 1) : ℕ) : ℝ) * c n (k + 1) + c n k := by
  unfold c
  have hterm : ∀ j ∈ range (k + 2),
      (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (n + 1) =
        ((n + 1 + 2 * (k + 1) : ℕ) : ℝ) *
          ((-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j n) +
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) *
          (- (2 : ℝ) * ((k + 1 - j : ℕ) : ℝ)) * b j n := by
    intro j hj
    rw [mem_range] at hj
    rw [bs j n]
    have hsub : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    push_cast
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  rw [add_div, mul_div_assoc]
  congr 1
  -- Second sum equals c n k
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hsum2 : ∀ j ∈ range (k + 1),
      (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) *
        (- (2 : ℝ) * ((k + 1 - j : ℕ) : ℝ)) * b j n =
      (2 * ((k + 1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * b j n) := by
    intro j hj
    rw [mem_range] at hj
    have hpow : (-1 : ℝ) ^ (k + 1 - j) = - (-1 : ℝ) ^ (k - j) := by
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hch : ((k + 1 - j : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
      have hnat : (k + 1 - j) * Nat.choose (k + 1) j = (k + 1) * Nat.choose k j := by
        have h1 := Nat.choose_mul_succ_eq k j
        -- h1 : C(k, j) * (k + 1) = C(k + 1, j) * (k + 1 - j)
        have h2 : Nat.choose (k + 1) j * (k + 1 - j) = Nat.choose k j * (k + 1) := by
          have hsym1 : Nat.choose (k + 1) j = Nat.choose (k + 1) (k + 1 - j) :=
            (Nat.choose_symm (by omega)).symm
          have hsym2 : Nat.choose k j = Nat.choose k (k - j) :=
            (Nat.choose_symm (by omega)).symm
          rw [hsym1, hsym2]
          have hidx : k + 1 - j = (k - j) + 1 := by omega
          rw [hidx]
          have h3 := Nat.add_one_mul_choose_eq k (k - j)
          linarith
        linarith
      exact_mod_cast hnat
    rw [hpow]
    calc -(-1 : ℝ) ^ (k - j) * ↑((k + 1).choose j) * (-(2 : ℝ) * ↑(k + 1 - j)) * b j n
        = 2 * (-1 : ℝ) ^ (k - j) * (↑(k + 1 - j) * ↑((k + 1).choose j)) * b j n := by ring
      _ = 2 * (-1 : ℝ) ^ (k - j) * (↑(k + 1) * ↑(k.choose j)) * b j n := by rw [hch]
      _ = 2 * ↑(k + 1) * ((-1 : ℝ) ^ (k - j) * ↑(k.choose j) * b j n) := by ring
  rw [sum_congr rfl hsum2, ← mul_sum]
  have hden : (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) =
      (2 * ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hden]
  have hne : (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hne]

private lemma cg : ∀ n k : ℕ, n < k → c n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' => exact c0s k'
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [cs, ih (k' + 1) (by omega), ih k' (by omega)]
      ring

private lemma cd (n : ℕ) : c n n = 1 := by
  induction n with
  | zero => exact c00
  | succ n ih =>
    rw [cs, cg n (n + 1) (by omega), ih]
    ring

private lemma cf0 (m : ℕ) :
    c (m + 3) 0 =
      ((3 * (m + 3) - 2 : ℕ) : ℝ) * c (m + 2) 0 -
      (((m + 2) * (3 * (m + 3) - 4) : ℕ) : ℝ) * c (m + 1) 0 +
      (((m + 1) ^ 2 * (m + 2) : ℕ) : ℝ) * c m 0 := by
  have h1 := bf 0 m
  have h2 := bs0 m
  simp only [c, Nat.reduceAdd, range_one, sum_singleton, Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.factorial_zero, mul_one, div_one]
  have ha : ((3 * (m + 3) - 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 7 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb : (((m + 2) * (3 * (m + 3) - 4) : ℕ) : ℝ) = ((m : ℝ) + 2) * (3 * (m : ℝ) + 5) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hc : (((m + 1) ^ 2 * (m + 2) : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) := by
    push_cast; ring
  rw [ha, hb, hc]
  push_cast at h1 h2
  linarith

private lemma cf1 (m k : ℕ) :
    c (m + 3) (k + 1) =
      c (m + 2) k +
      ((3 * (m + 3) - 2 : ℕ) : ℝ) * c (m + 2) (k + 1) -
      (((m + 2) * (3 * (m + 3) - 4) : ℕ) : ℝ) * c (m + 1) (k + 1) +
      (((m + 1) ^ 2 * (m + 2) : ℕ) : ℝ) * c m (k + 1) := by
  -- Equivalent to:
  -- c(m+3, k+1) - 3(m+2) c(m+2, k+1) + 3(m+2)(m+1) c(m+1, k+1) - (m+2)(m+1)m c(m, k+1)
  -- - (c(m+2, k+1) - 2(m+2) c(m+1, k+1) + (m+2)(m+1) c(m, k+1)) = c(m+2, k)
  have hlin :
      c (m + 3) (k + 1) - 3 * ((m + 2 : ℕ) : ℝ) * c (m + 2) (k + 1) +
        3 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * c (m + 1) (k + 1) -
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c m (k + 1) -
      (c (m + 2) (k + 1) - 2 * ((m + 2 : ℕ) : ℝ) * c (m + 1) (k + 1) +
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * c m (k + 1)) =
      c (m + 2) k := by
    unfold c
    set D : ℝ := (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)
    have hcombine :
        (∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (m + 3)) / D -
        3 * ((m + 2 : ℕ) : ℝ) * ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (m + 2)) / D) +
        3 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (m + 1)) / D) -
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j m) / D) -
        ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (m + 2)) / D -
          2 * ((m + 2 : ℕ) : ℝ) * ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j (m + 1)) / D) +
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((∑ j ∈ range (k + 2), (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * b j m) / D)) =
        (∑ j ∈ range (k + 2),
          (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) *
            ((b j (m + 3) - 3 * ((m + 2 : ℕ) : ℝ) * b j (m + 2) +
              3 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j (m + 1) -
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * b j m) -
             (b j (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b j (m + 1) +
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j m))) / D := by
      simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hcombine]
    have hsim : ∀ j ∈ range (k + 2),
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) *
          ((b j (m + 3) - 3 * ((m + 2 : ℕ) : ℝ) * b j (m + 2) +
            3 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j (m + 1) -
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * b j m) -
           (b j (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b j (m + 1) +
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j m)) =
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * (2 * (j : ℝ)) *
          (b j (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b j (m + 1) +
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b j m) := by
      intro j _
      rw [bf j m]
      push_cast
      ring
    rw [sum_congr rfl hsim]
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hshift : ∀ j ∈ range (k + 1),
        (-1 : ℝ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℝ) * (2 * ((j + 1 : ℕ) : ℝ)) *
          (b (j + 1) (m + 2) - 2 * ((m + 2 : ℕ) : ℝ) * b (j + 1) (m + 1) +
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * b (j + 1) m) =
        (2 * ((k + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * b j (m + 2)) := by
      intro j _
      rw [bs1 j m, Nat.succ_sub_succ_eq_sub]
      have hch : (Nat.choose (k + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
        have hnat : Nat.choose (k + 1) (j + 1) * (j + 1) = (k + 1) * Nat.choose k j := by
          have := Nat.add_one_mul_choose_eq k j
          linarith
        exact_mod_cast hnat
      calc (-1 : ℝ) ^ (k - j) * ↑((k + 1).choose (j + 1)) * (2 * ↑(j + 1)) * b j (m + 2)
          = 2 * (-1 : ℝ) ^ (k - j) * (↑((k + 1).choose (j + 1)) * ↑(j + 1)) * b j (m + 2) := by ring
        _ = 2 * (-1 : ℝ) ^ (k - j) * (↑(k + 1) * ↑(k.choose j)) * b j (m + 2) := by rw [hch]
        _ = 2 * ↑(k + 1) * ((-1 : ℝ) ^ (k - j) * ↑(k.choose j) * b j (m + 2)) := by ring
    rw [sum_congr rfl hshift, ← mul_sum]
    have hD : D = (2 * ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
      dsimp only [D]
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hD]
    have hne : (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hne]
  have ha : ((3 * (m + 3) - 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 7 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb : (((m + 2) * (3 * (m + 3) - 4) : ℕ) : ℝ) = ((m : ℝ) + 2) * (3 * (m : ℝ) + 5) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hc : (((m + 1) ^ 2 * (m + 2) : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) := by
    push_cast; ring
  rw [ha, hb, hc]
  push_cast at hlin
  linarith

private noncomputable def Q (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (n + 1), C (c n k) * X ^ k

private lemma Qc (n k : ℕ) : (Q n).coeff k = c n k := by
  unfold Q
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k < n + 1
  · rw [sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd (mem_range.mpr hkn) h
  · rw [sum_eq_zero]
    · exact (cg n k (by omega)).symm
    · intro j hj
      rw [mem_range] at hj
      have hne : k ≠ j := by omega
      simp [hne]

private lemma Q0 : Q 0 = 1 := by
  ext k
  rw [Qc]
  cases k with
  | zero => simp [c00]
  | succ k' => simp [c0s, coeff_one]

private lemma Q1 : Q 1 = X + 1 := by
  ext k
  rw [Qc]
  rcases k with _ | _ | k
  · simp [cz, c00]
  · rw [cs, c00, c0s]
    simp [coeff_one]
  · simp [cg 1 (k + 2) (by omega), coeff_X, coeff_one]

private lemma Q2 :
    Q 2 = X ^ 2 + C 5 * X + C 2 := by
  ext k
  rw [Qc]
  have hc10 : c 1 0 = 1 := by rw [cz, c00]; norm_num
  have hc11 : c 1 1 = 1 := cd 1
  have hc12 : c 1 2 = 0 := cg 1 2 (by omega)
  rcases k with _ | _ | _ | k
  · rw [cz, hc10]; simp
  · rw [cs, hc10, hc11]; simp; norm_num
  · rw [cs, hc11, hc12]; simp
  · simp [cg 2 (k + 3) (by omega), coeff_X_pow]

private lemma Qf (m : ℕ) :
    Q (m + 3) =
      (X + C ((3 * (m + 3) - 2 : ℕ) : ℝ)) * Q (m + 2) -
        C (((m + 2) * (3 * (m + 3) - 4) : ℕ) : ℝ) * Q (m + 1) +
        C (((m + 1) ^ 2 * (m + 2) : ℕ) : ℝ) * Q m := by
  rw [add_mul]
  ext k
  simp only [coeff_add, coeff_sub, coeff_C_mul, Qc]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, zero_add]
    exact cf0 m
  | succ k' =>
    rw [coeff_X_mul, Qc]
    exact cf1 m k'

private lemma Pe (n : ℕ) : polyP n = Q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact Q0.symm
    | 1 => exact Q1.symm
    | 2 => exact Q2.symm
    | m + 3 =>
      simp only [polyP]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      rw [h1, h2]
      exact (Qf m).symm

private lemma Qd (n : ℕ) :
    Q (n + 1) =
      (X + C ((n + 1 : ℕ) : ℝ)) * Q n +
        C 2 * X * (Q n).derivative := by
  ext k
  rw [Qc]
  simp only [add_mul, coeff_add, coeff_C_mul, mul_assoc]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, zero_add, mul_zero, add_zero, Qc]
    exact cz n
  | succ k' =>
    rw [coeff_X_mul, coeff_X_mul, coeff_derivative,
      Qc, Qc]
    rw [cs]
    push_cast
    ring

private lemma Qn (n : ℕ) : (Q n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Qc]
    exact cg n k hk
  · apply le_natDegree_of_ne_zero
    rw [Qc, cd]
    norm_num

private lemma Qm (n : ℕ) : (Q n).Monic := by
  rw [Monic, leadingCoeff, Qn, Qc, cd]

/-! ### Part 2: Rolle's theorem via u ↦ u^(n+1) * exp(-u^2/2) * Q_n(-u^2) -/

private lemma hd (n : ℕ) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ => t ^ (n + 1) * Real.exp (-(t ^ 2) / 2) * (Q n).eval (-(t ^ 2)))
      (u ^ n * Real.exp (-(u ^ 2) / 2) * (Q (n + 1)).eval (-(u ^ 2))) u := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * u ^ n) u := by
    simpa using hasDerivAt_pow (n + 1) u
  have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * u)) u := by
    have h := (hasDerivAt_pow 2 u).fun_neg
    simpa [pow_one] using h
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(u ^ 2) / 2) * (-u)) u := by
    have hdiv : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-u) u := by
      have h := hsq.div_const (2 : ℝ)
      have heq : -(2 * u) / 2 = -u := by ring
      rwa [heq] at h
    exact hdiv.exp
  have h3 : HasDerivAt (fun t : ℝ => (Q n).eval (-(t ^ 2)))
      ((Q n).derivative.eval (-(u ^ 2)) * (-(2 * u))) u := by
    have hp := (Q n).hasDerivAt (-(u ^ 2))
    exact hp.comp u hsq
  have h12 := h1.fun_mul h2
  have h123 := h12.fun_mul h3
  have hrec := congrArg (fun p => p.eval (-(u ^ 2))) (Qd n)
  simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
  have hderiv_eq :
      ((((n + 1 : ℕ) : ℝ) * u ^ n * Real.exp (-(u ^ 2) / 2) +
          u ^ (n + 1) * (Real.exp (-(u ^ 2) / 2) * (-u))) * (Q n).eval (-(u ^ 2)) +
        u ^ (n + 1) * Real.exp (-(u ^ 2) / 2) *
          ((Q n).derivative.eval (-(u ^ 2)) * (-(2 * u)))) =
      u ^ n * Real.exp (-(u ^ 2) / 2) * (Q (n + 1)).eval (-(u ^ 2)) := by
    rw [hrec]
    ring
  rw [← hderiv_eq]
  exact h123

private lemma tz (n : ℕ) :
    Filter.Tendsto
      (fun u : ℝ => u ^ (n + 1) * Real.exp (-(u ^ 2) / 2) * (Q n).eval (-(u ^ 2)))
      Filter.atTop (nhds 0) := by
  have hterm : ∀ k : ℕ,
      Filter.Tendsto (fun u : ℝ => u ^ (n + 1 + 2 * k) * Real.exp (-(u ^ 2) / 2))
        Filter.atTop (nhds 0) := by
    intro k
    have hbase : Filter.Tendsto (fun y : ℝ => y ^ (n + 1 + k) * Real.exp (-y))
        Filter.atTop (nhds 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1 + k)
    have hy : Filter.Tendsto (fun u : ℝ => u ^ 2 / 2) Filter.atTop Filter.atTop := by
      have hsq : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
    have hcomp : Filter.Tendsto (fun u : ℝ => (u ^ 2 / 2) ^ (n + 1 + k) * Real.exp (-(u ^ 2 / 2)))
        Filter.atTop (nhds 0) := hbase.comp hy
    have hscale : Filter.Tendsto
        (fun u : ℝ => (2 : ℝ) ^ (n + 1 + k) * ((u ^ 2 / 2) ^ (n + 1 + k) * Real.exp (-(u ^ 2 / 2))))
        Filter.atTop (nhds 0) := by
      simpa using hcomp.const_mul ((2 : ℝ) ^ (n + 1 + k))
    -- Squeeze: for u >= 1, 0 <= u^(n+1+2k) * exp(-u^2/2) <= u^(2*(n+1+k)) * exp(-u^2/2)
    refine squeeze_zero' ?_ ?_ hscale
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have h2eq : (2 : ℝ) ^ (n + 1 + k) * ((u ^ 2 / 2) ^ (n + 1 + k) * Real.exp (-(u ^ 2 / 2))) =
          u ^ (2 * (n + 1 + k)) * Real.exp (-(u ^ 2) / 2) := by
        rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity), ← pow_mul, neg_div]
      rw [h2eq]
      have hpow : u ^ (n + 1 + 2 * k) ≤ u ^ (2 * (n + 1 + k)) :=
        pow_le_pow_right₀ hu (by omega)
      have hexp : 0 ≤ Real.exp (-(u ^ 2) / 2) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hpow hexp
  have hexpand : ∀ u : ℝ,
      u ^ (n + 1) * Real.exp (-(u ^ 2) / 2) * (Q n).eval (-(u ^ 2)) =
        ∑ k ∈ range (n + 1),
          (c n k * (-1 : ℝ) ^ k) * (u ^ (n + 1 + 2 * k) * Real.exp (-(u ^ 2) / 2)) := by
    intro u
    unfold Q
    rw [eval_finset_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hneg : (-(u ^ 2)) ^ k = (-1 : ℝ) ^ k * u ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hneg, pow_add]
    ring
  simp_rw [hexpand]
  have hsum : Filter.Tendsto
      (fun u : ℝ => ∑ k ∈ range (n + 1),
        (c n k * (-1 : ℝ) ^ k) * (u ^ (n + 1 + 2 * k) * Real.exp (-(u ^ 2) / 2)))
      Filter.atTop (nhds (∑ _k ∈ range (n + 1), (0 : ℝ))) := by
    refine tendsto_finset_sum _ fun k _ => ?_
    simpa using (hterm k).const_mul (c n k * (-1 : ℝ) ^ k)
  simpa using hsum

private lemma mp {m : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = m)
    {r : Fin m → ℝ} (hr : StrictMono r) (hroots : ∀ i, p.eval (r i) = 0) :
    p = ∏ i : Fin m, (X - C (r i)) := by
  let q : Polynomial ℝ := ∏ i : Fin m, (X - C (r i))
  have hq_mon : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hq_deg : q.natDegree = m := by
    dsimp only [q]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp [natDegree_X_sub_C]
  have hdvd : q ∣ p := by
    dsimp only [q]
    refine prod_dvd_of_coprime ?_ fun i _ => ?_
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hr.injective hij
    · exact dvd_iff_isRoot.mpr (hroots i)
  rcases hdvd with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, mul_zero] at hu; exact hmon.ne_zero hu
  have hq_ne : q ≠ 0 := hq_mon.ne_zero
  have hu_deg : u.natDegree = 0 := by
    have h1 : p.natDegree = q.natDegree + u.natDegree := by
      rw [hu, natDegree_mul hq_ne hu_ne]
    omega
  have hu_mon : u.Monic := by
    rw [Monic]
    have hlc : p.leadingCoeff = q.leadingCoeff * u.leadingCoeff := by
      rw [hu, leadingCoeff_mul]
    rw [hmon.leadingCoeff, hq_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hu_eq : u = 1 := by
    rw [eq_C_of_natDegree_eq_zero hu_deg]
    have h0 : u.coeff 0 = 1 := by
      have := hu_mon.leadingCoeff
      rwa [leadingCoeff, hu_deg] at this
    rw [h0, map_one]
  rw [hu, hu_eq, mul_one]

private lemma eu {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ u, HasDerivAt f (f' u) u)
    (hfa : f a = 0)
    (hpos : ∀ u, a < u → 0 < f u)
    (htend : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ c, a < c ∧ f' c = 0 := by
  have hval_pos : 0 < f (a + 1) := hpos (a + 1) (by linarith)
  have hev : ∀ᶠ u in Filter.atTop, f u < f (a + 1) :=
    htend.eventually (gt_mem_nhds hval_pos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M0, hM0⟩
  let M : ℝ := max (a + 2) M0
  have hM_gt : a + 1 < M := by
    have : a + 2 ≤ M := le_max_left _ _
    linarith
  have hfaM : f M < f (a + 1) := hM0 M (le_max_right _ _)
  have hcont : ContinuousOn f (Set.Icc a M) := fun u _ => (hderiv u).continuousAt.continuousWithinAt
  have hne : (Set.Icc a M).Nonempty := ⟨a, le_rfl, by linarith⟩
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hca_ne : c ≠ a := by
    intro h
    have hle : f (a + 1) ≤ f c := hc_max ⟨by linarith, by linarith⟩
    rw [h, hfa] at hle
    linarith
  have hcM_ne : c ≠ M := by
    intro h
    have hle : f (a + 1) ≤ f c := hc_max ⟨by linarith, by linarith⟩
    rw [h] at hle
    linarith
  have hc_lt : a < c := lt_of_le_of_ne hc_mem.1 hca_ne.symm
  have hc_gt : c < M := lt_of_le_of_ne hc_mem.2 hcM_ne
  have hloc : IsLocalMax f c := by
    refine Filter.mem_of_superset (Ioo_mem_nhds hc_lt hc_gt) fun x hx => ?_
    exact hc_max ⟨hx.1.le, hx.2.le⟩
  exact ⟨c, hc_lt, hloc.hasDerivAt_eq_zero (hderiv c)⟩

private lemma Qr (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      Q n = ∏ i : Fin n, (X - C (r i)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp [Q0]
  | succ n ih =>
    rcases ih with ⟨r, hr_mono, hr_neg, hprod⟩
    let h : ℝ → ℝ := fun u => u ^ (n + 1) * Real.exp (-(u ^ 2) / 2) * (Q n).eval (-(u ^ 2))
    let h' : ℝ → ℝ := fun u => u ^ n * Real.exp (-(u ^ 2) / 2) * (Q (n + 1)).eval (-(u ^ 2))
    have hderiv : ∀ u, HasDerivAt h (h' u) u := hd n
    -- Define 0 = u 0 < u 1 < ... < u n
    let u : Fin (n + 1) → ℝ := fun k =>
      if hk : k.val = 0 then 0
      else Real.sqrt (- r ⟨n - k.val, by omega⟩)
    have hu_pos : ∀ k : Fin (n + 1), 0 < k.val → 0 < u k := by
      intro k hk
      have hne : k.val ≠ 0 := by omega
      simp only [u, dif_neg hne]
      exact Real.sqrt_pos.mpr (neg_pos.mpr (hr_neg _))
    have hu_mono : StrictMono u := by
      intro i j hij
      by_cases hi0 : i.val = 0
      · have hjpos : 0 < j.val := by omega
        have hui : u i = 0 := by simp only [u, dif_pos hi0]
        rw [hui]
        exact hu_pos j hjpos
      · have hj0 : j.val ≠ 0 := by omega
        simp only [u, dif_neg hi0, dif_neg hj0]
        refine Real.sqrt_lt_sqrt (neg_nonneg.mpr (hr_neg _).le) ?_
        have hlt : (⟨n - j.val, by omega⟩ : Fin n) < ⟨n - i.val, by omega⟩ := by
          change n - j.val < n - i.val
          omega
        linarith [hr_mono hlt]
    have hu_zero : ∀ k : Fin (n + 1), h (u k) = 0 := by
      intro k
      by_cases hk0 : k.val = 0
      · have huk : u k = 0 := by simp only [u, dif_pos hk0]
        simp [h, huk]
      · simp only [u, dif_neg hk0]
        have hsq : Real.sqrt (- r ⟨n - k.val, by omega⟩) ^ 2 = - r ⟨n - k.val, by omega⟩ :=
          Real.sq_sqrt (neg_nonneg.mpr (hr_neg _).le)
        have heval : (Q n).eval (- (Real.sqrt (- r ⟨n - k.val, by omega⟩) ^ 2)) = 0 := by
          rw [hsq, neg_neg, hprod, eval_prod]
          refine prod_eq_zero (mem_univ ⟨n - k.val, by omega⟩) ?_
          simp
        simp [h, heval]
    -- Find roots c_k ∈ (u_k, u_{k+1}) for k < n by Rolle's theorem
    have hrolle_bd : ∀ k : Fin n, ∃ c, u k.castSucc < c ∧ c < u k.succ ∧ h' c = 0 := by
      intro k
      have hlt : u k.castSucc < u k.succ := hu_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn h (Set.Icc (u k.castSucc) (u k.succ)) :=
        fun t _ => (hderiv t).continuousAt.continuousWithinAt
      have hd : ∀ t ∈ Set.Ioo (u k.castSucc) (u k.succ), HasDerivAt h (h' t) t :=
        fun t _ => hderiv t
      have heq : h (u k.castSucc) = h (u k.succ) := by rw [hu_zero, hu_zero]
      obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hlt hcont heq hd
      exact ⟨c, hc_mem.1, hc_mem.2, hc0⟩
    -- Find root c_n ∈ (u_last, +∞) by unbounded Rolle
    let uLast : ℝ := u ⟨n, Nat.lt_succ_self n⟩
    have hunb : ∃ c, uLast < c ∧ h' c = 0 := by
      let s : ℝ := (-1 : ℝ) ^ n
      have hsign : ∀ t, uLast < t → 0 < s * h t := by
        intro t ht
        have huLast_nonneg : 0 ≤ uLast := by
          by_cases hn0 : n = 0
          · subst hn0; simp [uLast, u]
          · exact (hu_pos ⟨n, Nat.lt_succ_self n⟩ (by dsimp; omega)).le
        have ht_pos : 0 < t := lt_of_le_of_lt huLast_nonneg ht
        have hlt_all : ∀ i : Fin n, -(t ^ 2) < r i := by
          intro i
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact i.elim0)
          have huLast_eq : uLast = Real.sqrt (- r ⟨0, hn_pos⟩) := by
            have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val ≠ 0 := by dsimp; omega
            simp only [uLast, u, dif_neg hne]
            have hidx : (⟨n - n, by omega⟩ : Fin n) = ⟨0, hn_pos⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
          have ht_gt : Real.sqrt (- r ⟨0, hn_pos⟩) < t := huLast_eq ▸ ht
          have hsq_lt : - r ⟨0, hn_pos⟩ < t ^ 2 := by
            have h1 : Real.sqrt (- r ⟨0, hn_pos⟩) ^ 2 < t ^ 2 :=
              sq_lt_sq' (by linarith [Real.sqrt_nonneg (- r ⟨0, hn_pos⟩)]) ht_gt
            rwa [Real.sq_sqrt (neg_nonneg.mpr (hr_neg _).le)] at h1
          have hr0_le : r ⟨0, hn_pos⟩ ≤ r i := hr_mono.monotone (Nat.zero_le i.val)
          linarith
        have hpeval : 0 < s * (Q n).eval (-(t ^ 2)) := by
          rw [hprod, eval_prod]
          have hprod_eq : s * (∏ i : Fin n, (X - C (r i)).eval (-(t ^ 2))) =
              ∏ i : Fin n, (r i - (-(t ^ 2))) := by
            have hcard : s = ∏ _i : Fin n, (-1 : ℝ) := by
              simp [s]
            rw [hcard, ← prod_mul_distrib]
            refine prod_congr rfl fun i _ => ?_
            simp only [eval_sub, eval_X, eval_C]
            ring
          rw [hprod_eq]
          exact prod_pos fun i _ => sub_pos.mpr (hlt_all i)
        have hfac_pos : 0 < t ^ (n + 1) * Real.exp (-(t ^ 2) / 2) := by positivity
        have : s * h t = (t ^ (n + 1) * Real.exp (-(t ^ 2) / 2)) * (s * (Q n).eval (-(t ^ 2))) := by
          dsimp only [h]; ring
        rw [this]
        exact mul_pos hfac_pos hpeval
      have hderiv_s : ∀ t, HasDerivAt (fun x => s * h x) (s * h' t) t :=
        fun t => (hderiv t).const_mul s
      have hfa_s : s * h uLast = 0 := by rw [hu_zero, mul_zero]
      have htend_s : Filter.Tendsto (fun x => s * h x) Filter.atTop (nhds 0) := by
        simpa using (tz n).const_mul s
      obtain ⟨c, hc_gt, hc0⟩ := eu hderiv_s hfa_s hsign htend_s
      have hs_ne : s ≠ 0 := by simp [s]
      exact ⟨c, hc_gt, (mul_eq_zero.mp hc0).resolve_left hs_ne⟩
    -- Assemble the n + 1 strictly increasing positive roots c 0 < c 1 < ... < c n
    choose cBd hcBd using hrolle_bd
    rcases hunb with ⟨cLast, hcLast_gt, hcLast0⟩
    let c : Fin (n + 1) → ℝ := fun k =>
      if hk : k.val < n then cBd ⟨k.val, hk⟩ else cLast
    have hc_pos : ∀ k : Fin (n + 1), 0 < c k := by
      intro k
      by_cases hk : k.val < n
      · simp only [c, dif_pos hk]
        have hu0_le : 0 ≤ u (⟨k.val, hk⟩ : Fin n).castSucc := by
          have : u ⟨0, Nat.zero_lt_succ n⟩ ≤ u (⟨k.val, hk⟩ : Fin n).castSucc :=
            hu_mono.monotone (Fin.zero_le _)
          simpa [u] using this
        linarith [(hcBd ⟨k.val, hk⟩).1]
      · simp only [c, dif_neg hk]
        have hu0_le : 0 ≤ uLast := by
          have : u ⟨0, Nat.zero_lt_succ n⟩ ≤ uLast := hu_mono.monotone (Fin.zero_le _)
          simpa [u] using this
        linarith
    have hc_mono : StrictMono c := by
      intro i j hij
      by_cases hj : j.val < n
      · have hi : i.val < n := by omega
        simp only [c, dif_pos hi, dif_pos hj]
        have h1 : cBd ⟨i.val, hi⟩ < u (⟨i.val, hi⟩ : Fin n).succ := (hcBd ⟨i.val, hi⟩).2.1
        have h2 : u (⟨i.val, hi⟩ : Fin n).succ ≤ u (⟨j.val, hj⟩ : Fin n).castSucc := by
          apply hu_mono.monotone
          change i.val + 1 ≤ j.val
          exact hij
        have h3 : u (⟨j.val, hj⟩ : Fin n).castSucc < cBd ⟨j.val, hj⟩ := (hcBd ⟨j.val, hj⟩).1
        linarith
      · have hi : i.val < n := by omega
        simp only [c, dif_pos hi, dif_neg hj]
        have h1 : cBd ⟨i.val, hi⟩ < u (⟨i.val, hi⟩ : Fin n).succ := (hcBd ⟨i.val, hi⟩).2.1
        have h2 : u (⟨i.val, hi⟩ : Fin n).succ ≤ uLast := by
          apply hu_mono.monotone
          change i.val + 1 ≤ n
          omega
        linarith
    have hc_root : ∀ k : Fin (n + 1), (Q (n + 1)).eval (- (c k) ^ 2) = 0 := by
      intro k
      have hh'0 : h' (c k) = 0 := by
        by_cases hk : k.val < n
        · simp only [c, dif_pos hk]
          exact (hcBd ⟨k.val, hk⟩).2.2
        · simp only [c, dif_neg hk]
          exact hcLast0
      have hfac : (c k) ^ n * Real.exp (-((c k) ^ 2) / 2) ≠ 0 := by
        have hck := hc_pos k
        positivity
      exact (mul_eq_zero.mp hh'0).resolve_left hfac
    -- Reverse to get strictly increasing negative roots r' i = - (c (Fin.rev i))^2
    let r' : Fin (n + 1) → ℝ := fun i => - (c (Fin.rev i)) ^ 2
    have hr'_mono : StrictMono r' := by
      intro i j hij
      dsimp only [r']
      have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
      have hclt : c (Fin.rev j) < c (Fin.rev i) := hc_mono hrev
      have hsq : c (Fin.rev j) ^ 2 < c (Fin.rev i) ^ 2 :=
        sq_lt_sq' (by linarith [hc_pos (Fin.rev j), hc_pos (Fin.rev i)]) hclt
      linarith
    have hr'_neg : ∀ i, r' i < 0 := fun i => by
      dsimp only [r']
      have := hc_pos (Fin.rev i)
      nlinarith
    have hr'_roots : ∀ i, (Q (n + 1)).eval (r' i) = 0 := fun i => hc_root (Fin.rev i)
    refine ⟨r', hr'_mono, hr'_neg,
      mp (Qm (n + 1)) (Qn (n + 1)) hr'_mono hr'_roots⟩

private lemma main_proof (n : ℕ) :
    (∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      polyP n = ∏ i : Fin n, (X - C (r i))) ∧
    (∀ z : ℂ, (map (algebraMap ℝ ℂ) (polyP n)).eval z = 0 →
      z.im = 0 ∧ z.re < 0) ∧
    (polyP n).Separable := by
  rw [Pe n]
  obtain ⟨r, hr_mono, hr_neg, hprod⟩ := Qr n
  refine ⟨⟨r, hr_mono, hr_neg, hprod⟩, ?_, ?_⟩
  · intro z hz
    rw [hprod, Polynomial.map_prod, eval_prod, prod_eq_zero_iff] at hz
    rcases hz with ⟨i, _, hi⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub,
      eval_X, eval_C, sub_eq_zero] at hi
    rw [hi]
    simp [hr_neg i]
  · rw [hprod]
    exact separable_prod' (fun i _ j _ hij =>
      pairwise_coprime_X_sub_C hr_mono.injective hij)
      (fun i _ => separable_X_sub_C)

end A321966Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a321966.main :=
  A321966Proof.main_proof
