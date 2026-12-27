import OMAStatements.S_oeis_a284405

namespace OMA.S_oeis_a284405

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

lemma vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 5 ∧ a 3 = 7 ∧ a 4 = 31 ∧ a 5 = 63 := by
  simp only [a,key]
  decide +kernel

lemma rel (n : ℕ) (hn : 5 ≤ n) :
    a (n + 1) = 2 ^ 1 * a n + (if bgOf n then ∑ j ∈ Finset.range 1, 2 ^ (1 - 1 - j) else 0) := by
  unfold a
  rw [show n + 1 + 1 = (n + 1) + 1 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 1,
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 2 ^ (n + 1 - (n + 1 + j)) else 0) =
        if bgOf n then 2 ^ (1 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 1 - (n + 1 + j) = 1 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma closed (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 2 ^ (1 + n) - 1 := by
  induction n, h using Nat.le_induction with
  | base => norm_num [vals]
  | succ n hn ih =>
    by_cases hn' : n = 4
    · subst n; norm_num [vals]
    have g : bgOf n = true := by unfold bgOf; rw [Nat.mod_one]; rfl
    rw [rel _ (by omega),g]
    simp [pow_succ] at ih ⊢
    linear_combination 2 * ih

lemma recQ (n : ℕ) (h : 6 ≤ n) : (a n : ℚ) = 3 * a (n - 1) - 2 * a (n - 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  simp (disch := omega) [closed,pow_add]
  ring

end OMA.S_oeis_a284405

open OMA.S_oeis_a284405 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284405.main := by
  refine ⟨?_, closed, ?_⟩
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 - 2 * X)) : ℚ⟦X⟧) = 1-3*X+2*X^2 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
  · intro n h
    qify
    exact recQ n h
