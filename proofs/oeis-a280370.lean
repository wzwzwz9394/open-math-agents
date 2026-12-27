import OMAStatements.S_oeis_a280370

namespace OMA.S_oeis_a280370

def W : ℕ := 4

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -W ∨ W < x ∨ y < -W ∨ W < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range (2 * W + 3)).all fun i => (List.range (2 * W + 3)).all fun j =>
    let p : ℤ × ℤ := (i - W - 1, j - W - 1)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -(W : ℤ) - 1 ≤ x ∧ x ≤ W + 1 ∧ -(W : ℤ) - 1 ≤ y ∧ y ≤ W + 1
  · have := h.2 (x + W + 1).toNat (by omega) (y + W + 1).toNat (by omega)
    rwa [show ((x + W + 1).toNat : ℤ) - W - 1 = x by omega,
      show ((y + W + 1).toNat : ℤ) - W - 1 = y by omega, eq_comm] at this
  · simp only [nbrs, List.countP_cons, List.countP_nil, dout s x y (by omega), dout s' x y (by omega),
      dout s (x + 1) y (by omega), dout s (x - 1) y (by omega), dout s x (y + 1) (by omega),
      dout s x (y - 1) (by omega), h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 0, 0, 16, 0, 0, 0, 0]),
    (true, [511, 511, 511, 495, 471, 495, 511, 511, 511]),
    (false, [0, 0, 0, 16, 56, 16, 0, 0, 0]),
    (true, [511, 511, 495, 455, 387, 455, 495, 511, 511])]

def ix (t : ℕ) : ℕ := if t < 2 then t else 2 + (t - 2) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 4, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
  decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    have h := hok.1
    simp only [beq_iff_eq, List.all_eq_true, List.mem_range] at h
    by_cases hw : -(W : ℤ) ≤ x ∧ x ≤ W ∧ -(W : ℤ) ≤ y ∧ y ≤ W
    · have := h (x + W).toNat (by omega) (y + W).toNat (by omega)
      rwa [show ((x + W).toNat : ℤ) - W = x by omega, show ((y + W).toNat : ℤ) - W = y by omega, eq_comm] at this
    · rw [dout _ _ _ (by omega)]
      simp [state, ix, stages]
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok.2 (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma period (t : ℕ) (ht : 2 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (2 + (t - 2) % 2) default).1

lemma outside (t : ℕ) (ht : 2 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 1 ∧ a 4 = 24 ∧ a 5 = 7 ∧ a 6 = 96 ∧ a 7 = 31 := by
  simp only [a,key]
  decide +kernel


lemma rel (n : ℕ) (hn : 4 ≤ n) :
    a (n + 2) = 2 ^ 2 * a n + (if bgOf n then ∑ j ∈ Finset.range 2, 2 ^ (2 - 1 - j) else 0) := by
  unfold a
  rw [show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 2,
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 2 ^ (n + 2 - (n + 1 + j)) else 0) =
        if bgOf n then 2 ^ (2 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 2 - (n + 1 + j) = 2 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((2 : ℚ) - 1) * (a (4 + 2 * m) : ℚ) + 0 = (24 : ℚ) * (2 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (4 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (4 + 2 * m - 2) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 4 + 2 * (m + 1) = (4 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (2 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 2 = 0) : (2 : ℚ) ^ 4 * (((2 : ℚ) - 1) * (a n : ℚ) + 0) = (24 : ℚ) * (2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 2 * m := ⟨(n - 4) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (2 : ℚ) ^ 4 * h

lemma cf1 (m : ℕ) : ((2 : ℚ) - 1) * (a (5 + 2 * m) : ℚ) + 1 = (8 : ℚ) * (2 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (5 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (5 + 2 * m - 2) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 5 + 2 * (m + 1) = (5 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
    linear_combination (2 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 2 = 1) : (2 : ℚ) ^ 5 * (((2 : ℚ) - 1) * (a n : ℚ) + 1) = (8 : ℚ) * (2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨(n - 5) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (2 : ℚ) ^ 5 * h

lemma recQ (n : ℕ) (hn : 6 ≤ n) : (a n : ℚ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  rcases Nat.lt_or_ge n 8 with h|h
  · interval_cases n <;> norm_num [vals]
  · obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
    simp only [Nat.add_sub_cancel,Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · have h0 := cfn0 m (by omega) (by omega)
      have h2 := cfn0 (m+2) (by omega) (by omega)
      have h4 := cfn0 (m+4) (by omega) (by omega)
      simp only [pow_add] at h0 h2 h4
      linarith only [h0,h2,h4]
    · have h0 := cfn1 m (by omega) (by omega)
      have h2 := cfn1 (m+2) (by omega) (by omega)
      have h4 := cfn1 (m+4) (by omega) (by omega)
      simp only [pow_add] at h0 h2 h4
      linarith only [h0,h2,h4]

end OMA.S_oeis_a280370

open PowerSeries OMA.S_oeis_a280370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280370.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn hp
    rcases Nat.lt_or_ge n 4 with h|h
    · interval_cases n <;> norm_num [vals] at *
    have e := cfn0 n (by omega) (Nat.even_iff.mp hp)
    rw [hp.neg_pow]
    linear_combination e/16
  · intro n hn hp
    rcases Nat.lt_or_ge n 4 with h|h
    · interval_cases n <;> norm_num [vals] at *
    have e := cfn1 n (by omega) (Nat.odd_iff.mp hp)
    rw [hp.neg_pow]
    linear_combination e/32
  · intro n h
    qify
    exact recQ n h
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) : ℚ⟦X⟧) = 1-5*X^2+4*X^4 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
