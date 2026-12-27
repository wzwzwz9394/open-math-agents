import OMAStatements.S_oeis_a203650

namespace OMA.P_oeis_a203650

open OMA.S_oeis_a203650 PowerSeries Finset

/-- A row of the array. -/
abbrev R := Fin 3 → Fin 5

def ok (r c : R) := ∀ j : Fin 2, r j.castSucc = c j.succ ∨ r j.succ = c j.castSucc
instance (r c : R) : Decidable (ok r c) := by unfold ok; infer_instance

def W : ℕ → R → ℕ
  | 0,_ => 1
  | n+1,r => ∑ c : R, if ok r c then W n c else 0

lemma count (n : ℕ) (r : R) :
    (∑ x : Fin n → R, if SubblockCondition (Fin.cons r x : Fin (n+1) → R)
        then 1 else 0) = W n r := by
  induction n generalizing r with
  | zero => simp [SubblockCondition,W]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun c _ => ?_
    rw [← ih]
    have e (x : Fin n → R) :
        SubblockCondition (Fin.cons r (Fin.cons c x) : Fin (n+2) → R) ↔
        ok r c ∧ SubblockCondition (Fin.cons c x : Fin (n+1) → R) := by
      rw [SubblockCondition,Fin.forall_fin_succ]
      simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
      rfl
    by_cases h : ok r c <;> simp [Fin.consEquiv,e,h]

lemma value (n : ℕ) : a n = ((∑ r : R, W n r : ℕ) : ℚ)/25 := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  exact congrArg (fun q : ℕ => (q : ℚ)/25) (sum_congr rfl fun r _ => count n r)

def deg (r : R) := if r 0 = r 2 then 29 else 13

lemma init : ∀ r, W 1 r = deg r := by decide +kernel

lemma totalDeg : ∀ p : R, (∑ c : R, if ok p c then deg c else 0) = 17*deg p+28*1 := by
  decide +kernel

lemma step (n : ℕ) (r : R) : W (n+2) r = 17*W (n+1) r + 28*W n r := by
  induction n generalizing r with
  | zero =>
    change W 2 r = 17 * W 1 r + 28 * W 0 r
    rw [W.eq_2 r 1,W.eq_1]
    simp_rw [init]
    rw [totalDeg]
  | succ n ih =>
    rw [W,W.eq_2 r (n+1),W.eq_2 r n,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split <;> simp [ih]

lemma recn (n : ℕ) : a (n+2) = 17*a (n+1)+28*a n := by
  simp only [value,step,sum_add_distrib,← mul_sum]
  push_cast
  ring

lemma a0 : a 0 = 5 := by rw [value]; decide +kernel
lemma a1 : a 1 = 81 := by rw [value]; simp_rw [init]; decide +kernel

theorem gf :
    (1 - 17 * X - 28 * X ^ 2) * PowerSeries.mk (fun n => if n = 0 then 0 else a n) =
      (X * (81 + 140 * X) : PowerSeries ℚ) := by
  have a2 : a 2 = 1517 := by rw [recn 0,a1,a0]; norm_num
  rw [mul_comm _ (PowerSeries.mk _)]
  ext (_|_|_|m) <;>
    simp [a1,a2,pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  linear_combination recn (m+1)

lemma exactValue (n : ℕ) :
    2 * Real.sqrt 401 * (a n : ℝ) * 2^n =
      (17-Real.sqrt 401)^n*(-77+5*Real.sqrt 401) +
      (17+Real.sqrt 401)^n*(77+5*Real.sqrt 401) := by
  have hs : Real.sqrt 401 ^ 2 = 401 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => rw [a0]; push_cast; ring
  | one => rw [a1]; push_cast; ring
  | more n u v =>
    rw [recn]
    push_cast
    linear_combination 34*v+112*u-
      ((17-Real.sqrt 401)^n*(-77+5*Real.sqrt 401)+(17+Real.sqrt 401)^n*(77+5*Real.sqrt 401))*hs

end OMA.P_oeis_a203650

open OMA.P_oeis_a203650 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203650.main := by
  refine ⟨gf,fun n _ => ?_⟩
  have h0 : Real.sqrt 401 ≠ 0 := by positivity
  have hz : (2 : ℝ) ^ (-1 - (n : ℤ)) = (2 ^ n)⁻¹ / 2 := by
    rw [show (-1 - (n : ℤ)) = -(n : ℤ) + (-1) by ring, zpow_add₀ two_ne_zero, zpow_neg,
      zpow_natCast]
    norm_num
    ring
  rw [hz]
  field_simp
  linear_combination exactValue n
