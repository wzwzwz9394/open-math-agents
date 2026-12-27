import OMAStatements.S_oeis_a284403
-- oeis-a284403: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a284403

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
    (true, [2047, 2047, 2047, 2047, 1935, 1967, 1935, 2047, 2047, 2047, 2047]),
    (true, [2047, 2047, 2047, 2047, 2047, 2015, 2047, 2047, 2047, 2047, 2047]),
    (true, [2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047, 2047])]

def ix (t : ℕ) : ℕ := if t < 4 then t else 4 + (t - 4) % 1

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

lemma period (t : ℕ) (ht : 4 ≤ t) : state (t + 1) = state t := by
  rw [key, key, show ix (t + 1) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (4 + (t - 4) % 1) default).1

lemma outside (t : ℕ) (ht : 4 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 101 ∧ a 3 = 1110 ∧ a 4 = 11111 ∧ a 5 = 111111 := by
  simp only [a,key]
  decide +kernel

lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n (-(d : ℤ), 0) then 10 ^ d else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
  congr 2
  push_cast [show d ≤ n by omega]
  ring

lemma rel (n : ℕ) (hn : 5 ≤ n) :
    a (n + 1) = a n + (if bgOf n then ∑ j ∈ Finset.range 1, 10 ^ (n + 1 + j) else 0) := by
  rw [low_form, low_form, show n + 1 + 1 = (n + 1) + 1 by ring, Finset.sum_range_add,
    period n (by omega)]
  congr 1
  have h : ∀ j ∈ Finset.range 1,
      (if state n (-((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 1 + j) else 0) =
      if bgOf n then 10 ^ (n + 1 + j) else 0 := by
    intro j _
    rw [outside n (by omega) _ (by unfold W; push_cast; omega)]
  rw [Finset.sum_congr rfl h]
  cases bgOf n <;> simp

lemma closed (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = (10 ^ (1 + n) - 1) / 9 := by
  induction n, h using Nat.le_induction with
  | base => norm_num [vals]
  | succ n hn ih =>
    by_cases hn' : n = 4
    · subst n; norm_num [vals]
    have g : bgOf n = true := by unfold bgOf; rw [Nat.mod_one]; rfl
    rw [rel _ (by omega),g]
    simp [pow_succ] at ih ⊢
    linear_combination 1 * ih

lemma recQ (n : ℕ) (h : 6 ≤ n) : (a n : ℚ) = 11 * a (n - 1) - 10 * a (n - 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  simp (disch := omega) [closed,pow_add]
  ring

end OMA.S_oeis_a284403

open OMA.S_oeis_a284403 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284403.main := by
  refine ⟨?_, closed, ?_⟩
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 - 10 * X)) : ℚ⟦X⟧) = 1-11*X+10*X^2 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
  · intro n h
    qify
    exact recQ n h
