import OMAStatements.S_oeis_a277864

namespace OMA.S_oeis_a277864

lemma far (n : ℕ) (x y : ℤ) (h : x < -n ∨ n < x ∨ y < -n ∨ n < y) :
    state n (x,y) = decide (n%2=1) := by
  induction n generalizing x y with
  | zero =>
    simp only [state,decide_eq_decide,Prod.mk.injEq]
    omega
  | succ n ih =>
    simp only [state,nbrs,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega),List.countP_cons,List.countP_nil]
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;>
      simp only [Nat.add_mod n 1 2,e] <;> rfl

lemma period (n : ℕ) : state (n+2) = state n := by
  induction n with
  | zero =>
    funext ⟨x,y⟩
    by_cases b : x < -2 ∨ 2 < x ∨ y < -2 ∨ 2 < y
    · rw [far 2 x y (by omega),far 0 x y (by omega)]
    have e : ∀ i j : Fin 5, state 2 ((i.val : ℤ)-2, (j.val : ℤ)-2) =
        state 0 ((i.val : ℤ)-2, (j.val : ℤ)-2) := by decide +kernel
    have h := e ⟨(x+2).toNat,by omega⟩ ⟨(y+2).toNat,by omega⟩
    dsimp only at h
    rwa [show ((x+2).toNat : ℤ)-2=x by omega,show ((y+2).toNat : ℤ)-2=y by omega] at h
  | succ n ih =>
    funext p
    rw [state,ih]
    rfl

lemma vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1101 := by decide +kernel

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


lemma rel (n : ℕ) :
    (a (n+2) : ℚ) = a n + if n%2=1 then 11 * 10^(n+1) else 0 := by
  rw [low_form,Finset.sum_range_succ,Finset.sum_range_succ,period,← low_form,
    far n _ 0 (by omega),far n _ 0 (by omega)]
  by_cases e : n%2=1 <;> simp [e,pow_succ]
  ring

lemma gfrec0 (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = ((101 : ℚ)) * (a (n - 2) : ℚ) + ((-100 : ℚ)) * (a (n - 4) : ℚ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  have e := rel (k+2)
  have f := rel k
  simp only [Nat.add_mod_right,Nat.add_sub_cancel,Nat.reduceSubDiff,pow_succ] at e f ⊢
  split_ifs at * <;> linarith only [e,f]

open PowerSeries in
/-- G.f.: (1+x-100*x^2+1000*x^3) / ((1-x)*(1+x)*(1-10*x)*(1+10*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1+X-100*X ^ 2+1000*X ^ 3)) * (((1-X)*(1+X)*(1-10*X)*(1+10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((((1-X)*(1+X)*(1-10*X)*(1+10*X))) : ℚ⟦X⟧) = 1-101*X^2+100*X^4 by ring]
  ext (_|_|_|_|m) <;>
    simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,coeff_X,← map_ofNat C] <;> norm_num
  have hr := gfrec0 (m+4) (by omega)
  simp [Nat.add_assoc] at hr ⊢
  linarith only [hr]

/-- a(n) = (-41+50*(-1)^n-(-2)^n*5^(1+n)+2^n*5^(1+n))/9 -/
theorem closed1 (n : ℕ)  : (a n : ℚ) = (((((-(41 : ℚ)) + ((50 : ℚ) * ((-(1 : ℚ)) ^ n))) - (((-(2 : ℚ)) ^ n) * ((5 : ℚ) ^ (1 + n)))) + (((2 : ℚ) ^ n) * ((5 : ℚ) ^ (1 + n)))) / (9 : ℚ)) := by
  induction n using Nat.twoStepInduction with
  | zero | one => norm_num [vals]
  | more n ih _ =>
    rw [rel,ih]
    obtain ⟨k,rfl|rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
    · rw [if_neg (by omega)]
      simp only [pow_add,pow_mul,even_two.neg_pow]
      ring
    · rw [if_pos (by omega)]
      rw [show (10 : ℚ) = 2*5 by norm_num,mul_pow]
      simp only [pow_add,pow_mul,even_two.neg_pow]
      ring

end OMA.S_oeis_a277864

open OMA.S_oeis_a277864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277864.main := by
  exact ⟨gf0,
    fun n => (closed1 n).trans (by ring)⟩
