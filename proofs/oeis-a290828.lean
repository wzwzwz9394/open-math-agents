import OMAStatements.S_oeis_a290828

namespace OMA.S_oeis_a290828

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

-- From the first step on, only the central 3 × 3 block can differ from the background.
def sim (n : ℕ) (p : ℤ × ℤ) : Bool :=
  if n = 0 then decide (p = (0,0)) else
  if -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 then
    (([0,325,186,341,170,341] : List ℕ).getD n 0).testBit
      ((p.1+1).toNat + 3*(p.2+1).toNat)
  else true

lemma edge (n : ℕ) (x y : ℤ) (h : x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y) :
    sim n (x,y) = decide (0 < n) := by
  cases n <;> simp [sim] <;> omega

lemma spec (n : ℕ) (h : n ≤ 5) : state n = sim n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ⟨x,y⟩
    rw [state,ih (by omega)]
    by_cases b : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
    · have e : ∀ t i j : Fin 5,
          let p : ℤ × ℤ := (i.val-2,j.val-2)
          rule (sim t p) ((nbrs p).countP (sim t)) = sim (t.val+1) p := by decide +kernel
      have z := e ⟨n,by omega⟩ ⟨(x+2).toNat,by omega⟩ ⟨(y+2).toNat,by omega⟩
      dsimp only at z
      rwa [show ((x+2).toNat : ℤ)-2=x by omega,show ((y+2).toNat : ℤ)-2=y by omega] at z
    · simp only [nbrs,List.countP_cons,List.countP_nil,edge n x y (by omega),
        edge n (x+1) y (by omega),edge n (x-1) y (by omega),edge n x (y+1) (by omega),
        edge n x (y-1) (by omega),edge (n+1) x y (by omega)]
      cases n <;> simp only [Nat.zero_lt_succ,decide_true] <;> rfl

lemma period (n : ℕ) (h : 3 ≤ n) : state (n+2) = state n := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [spec 5 (by decide),spec 3 (by decide)]
    rfl
  | succ n h ih =>
    funext p
    rw [state,ih]
    rfl

lemma vals : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 15 ∧ a 4 = 28 ∧ a 5 = 63 := by
  simp (disch := decide) only [a,spec]
  decide +kernel

lemma rel (n : ℕ) (h : 3 ≤ n) : (a (n+2) : ℚ) = a n + 2^(n+1) + 2^(n+2) := by
  have f (x : ℤ) (h : n < x) : state n (x,x) = true := by
    rw [far n x x (by omega)]
    exact decide_eq_true (by omega)
  rw [a,Finset.sum_range_succ,Finset.sum_range_succ,period n h,← a]
  simp [f (n+1) (by omega),f (n+2) (by omega)]

lemma closed (n : ℕ) (h : 3 ≤ n) :
    (a n : ℚ) = 2^(n+1) - if Even n then 4 else 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _|_|_|_|_|m
    all_goals try omega
    all_goals try (norm_num [vals,Nat.even_iff]; done)
    rw [rel (m+3) (by omega),ih (m+3) (by omega) (by omega)]
    have ep : Even (m+3+2) ↔ Even (m+3) := by simp only [Nat.even_iff]; omega
    rw [if_congr ep rfl rfl]
    ring

lemma recQ (n : ℕ) (hn : 6 ≤ n) : (a n : ℚ) = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := rel (m+3) (by omega)
  have g := rel (m+4) (by omega)
  simp [pow_succ] at h g ⊢
  linear_combination g - 2*h

end OMA.S_oeis_a290828

open PowerSeries OMA.S_oeis_a290828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290828.main := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 + X) * (1 - 2 * X)) : ℚ⟦X⟧) = 1-2*X-X^2+2*X^3 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
  · intro n hn hp
    rw [closed _ hn,if_pos hp,pow_succ]
    ring
  · intro n hn hp
    rw [closed _ hn,if_neg (Nat.not_even_iff_odd.mpr hp)]
  · intro n h
    qify
    exact recQ n h
