import OMAStatements.S_oeis_a290813
-- oeis-a290813: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a290813

def W : ℕ := 5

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
  [(false, [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2015, 1935, 2015, 2047, 2047, 2047, 2047]),
    (true, [2047, 2047, 2047, 2047, 1967, 2047, 1967, 2047, 2047, 2047, 2047]),
    (true, [2047, 2047, 2047, 2047, 2015, 1967, 2015, 2047, 2047, 2047, 2047]),
    (true, [2047, 2047, 2047, 2047, 1967, 2015, 1967, 2047, 2047, 2047, 2047])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 5, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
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

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 2) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 101 ∧ a 3 = 1111 ∧ a 4 = 11100 ∧ a 5 = 111111 ∧ a 6 = 1111100 ∧ a 7 = 11111111 := by
  simp only [a,key]
  decide +kernel

lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n ((d : ℤ), (d : ℤ)) then 10 ^ d else 0 := rfl

lemma rel (n : ℕ) (hn : 5 ≤ n) :
    a (n + 2) = a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (n + 1 + j) else 0) := by
  rw [low_form, low_form, show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add,
    period n (by omega)]
  congr 1
  have h : ∀ j ∈ Finset.range 2,
      (if state n (((n + 1 + j : ℕ) : ℤ), ((n + 1 + j : ℕ) : ℤ)) then 10 ^ (n + 1 + j) else 0) =
      if bgOf n then 10 ^ (n + 1 + j) else 0 := by
    intro j _
    rw [outside n (by omega) _ (by unfold W; push_cast; omega)]
  rw [Finset.sum_congr rfl h]
  cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (6 + 2 * m) : ℚ) = 1 * (10 : ℚ) ^ (6 + 2 * m + 1) + (-100 : ℚ) := by
  have hb : ∀ m, bgOf (6 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (6 + 2 * m - 3) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 6 + 2 * (m + 1) = (6 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination ih

lemma cfn0 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 0) : ((10 : ℚ) - 1) * (a n : ℚ) = 1 * (10 : ℚ) ^ (n + 1) + (-100 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + 2 * m := ⟨(n - 6) / 2, by omega⟩
  exact cf0 m

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (5 + 2 * m) : ℚ) = 1 * (10 : ℚ) ^ (5 + 2 * m + 1) + (-1 : ℚ) := by
  have hb : ∀ m, bgOf (5 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (5 + 2 * m - 3) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 5 + 2 * (m + 1) = (5 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination ih

lemma cfn1 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 1) : ((10 : ℚ) - 1) * (a n : ℚ) = 1 * (10 : ℚ) ^ (n + 1) + (-1 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨(n - 5) / 2, by omega⟩
  exact cf1 m

lemma gfrec0 (n : ℕ) (hn : 6 ≤ n) : (a n : ℚ) = ((10 : ℚ)) * (a (n - 1) : ℚ) + ((1 : ℚ)) * (a (n - 2) : ℚ) + ((-10 : ℚ)) * (a (n - 3) : ℚ) := by
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [vals]
  · obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n-3,by omega⟩
    simp only [Nat.add_sub_cancel,Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · have h0 := cfn0 m (by omega) (by omega)
      have h1 := cfn1 (m+1) (by omega) (by omega)
      have h2 := cfn0 (m+2) (by omega) (by omega)
      have h3 := cfn1 (m+3) (by omega) (by omega)
      simp only [pow_add] at h0 h1 h2 h3
      linarith only [h0,h1,h2,h3]
    · have h0 := cfn1 m (by omega) (by omega)
      have h1 := cfn0 (m+1) (by omega) (by omega)
      have h2 := cfn1 (m+2) (by omega) (by omega)
      have h3 := cfn0 (m+3) (by omega) (by omega)
      simp only [pow_add] at h0 h1 h2 h3
      linarith only [h0,h1,h2,h3]

open PowerSeries in
/-- G.f.: (1 + 101*x^3 - 11*x^4 + 10*x^5) / ((1 - x)*(1 + x)*(1 - 10*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 + 101*X ^ 3 - 11*X ^ 4 + 10*X ^ 5)) * (((1 - X)*(1 + X)*(1 - 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((((1 - X)*(1 + X)*(1 - 10*X))) : ℚ⟦X⟧) = 1-10*X-X^2+10*X^3 by ring]
  ext (_|_|_|_|_|_|m) <;>
    simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
  have hr := gfrec0 (m+6) (by omega)
  simp [Nat.add_assoc] at hr ⊢
  linarith only [hr]

/-- a(n) = 10*(10^n - 10)/9 for n>2 and even -/
theorem closed1 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = (((10 : ℚ) * (((10 : ℚ) ^ n) - (10 : ℚ))) / (9 : ℚ)) := by
  rcases Nat.lt_or_ge n 5 with lt|ge
  · interval_cases n <;> norm_num [vals] at *
  · have h := cfn0 n ge hp
    simp only [pow_succ] at h ⊢
    linarith only [h]

/-- a(n) = (10^(n+1) - 1)/9 for n>2 and odd -/
theorem closed2 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 1) : (a n : ℚ) = ((((10 : ℚ) ^ (n + 1)) - (1 : ℚ)) / (9 : ℚ)) := by
  rcases Nat.lt_or_ge n 5 with lt|ge
  · interval_cases n <;> norm_num [vals] at *
  · have h := cfn1 n ge hp
    simp only [pow_succ] at h ⊢
    linarith only [h]

/-- a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) for n>5 -/
theorem recurrence3 (n : ℕ) (hn : 6 ≤ n) : (a n : ℤ) = ((((10 : ℤ) * (a (n - 1) : ℤ)) + (a (n - 2) : ℤ)) - ((10 : ℤ) * (a (n - 3) : ℤ))) := by
  qify
  linarith [gfrec0 n hn]

end OMA.S_oeis_a290813

open OMA.S_oeis_a290813 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290813.main := by
  exact ⟨gf0,
    fun n hn hp => (closed1 n (by omega) (Nat.even_iff.mp hp)).trans (by ring),
    fun n hn hp => (closed2 n (by omega) (Nat.odd_iff.mp hp)).trans (by ring),
    fun n hn => (recurrence3 n (by omega)).trans (by ring)⟩
