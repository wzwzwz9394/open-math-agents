import OMAStatements.S_oeis_a290662

namespace OMA.S_oeis_a290662

lemma far (n : ℕ) (x y : ℤ) (h : x < -n ∨ n < x ∨ y < -n ∨ n < y) :
    state n (x,y) = decide (0 < n) := by
  induction n generalizing x y with
  | zero =>
    simp only [state,decide_eq_decide,Prod.mk.injEq]
    omega
  | succ n ih =>
    simp only [state,nbrs,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega),List.countP_cons,List.countP_nil]
    cases n <;> simp only [Nat.zero_lt_succ,decide_true] <;> rfl

lemma period (n : ℕ) (h : 1 ≤ n) : state (n+2) = state n := by
  induction n,h using Nat.le_induction with
  | base =>
    funext ⟨x,y⟩
    by_cases b : x < -3 ∨ 3 < x ∨ y < -3 ∨ 3 < y
    · rw [far 3 x y (by omega),far 1 x y (by omega)]
      rfl
    push Not at b
    obtain ⟨l,u,m,v⟩ := b
    interval_cases x <;> interval_cases y <;> decide +kernel
  | succ n h ih =>
    funext p
    rw [state,ih]
    rfl

lemma vals : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 15 := by decide +kernel

lemma rel (n : ℕ) (hn : 1 ≤ n) : a (n+2) = 2 ^ 2 * a n + 3 := by
  unfold a
  rw [show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have f (x : ℤ) (h : n < x) : state n (x,x) = true := by
      rw [far n x x (by omega)]
      exact decide_eq_true (by omega)
    simp [Finset.sum_range_succ,f (n+1) (by omega),f (n+1+1) (by omega)]

lemma recQ (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = a (n-1) + 4*a (n-2) - 4*a (n-3) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp
  rw [rel (m+2) (by omega),rel (m+1) (by omega)]
  push_cast
  ring

end OMA.S_oeis_a290662

open PowerSeries OMA.S_oeis_a290662 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290662.main := by
  refine ⟨?_,?_⟩
  · intro n h
    qify
    exact recQ n h
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((X - 1) * (2 * X - 1) * (2 * X + 1)) : ℚ⟦X⟧) = 1-X-4*X^2+4*X^3 by ring]
    ext (_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+4) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
