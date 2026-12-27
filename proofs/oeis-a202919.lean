import OMAStatements.S_oeis_a202919
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a202919 Finset PowerSeries

-- Make k strict moves followed by n ordinary ones. Each strict move
-- raises the total height, which is at most nine.
def moves (r : Row) := (univ.filter (follows r)).erase r
def T : ℕ → ℕ → Row → ℤ
  | 0,n,r => (gridFrom n r).card
  | k+1,n,r => ∑ s ∈ moves r, T k n s

def height (r) := firstHeight r + secondHeight r

theorem stop (k n r) (h : 9 < height r + k) : T k n r = 0 := by
  induction k generalizing r with
  | zero =>
    have := (show ∀ i : Row, height i ≤ 9 by decide) r
    omega
  | succ k ih =>
    rw [T]
    refine sum_eq_zero fun s hs => ih s ?_
    simp only [moves,mem_erase,mem_filter,follows,mem_univ,true_and,ne_eq,
      Fin.ext_iff,firstHeight,secondHeight] at hs
    unfold height firstHeight secondHeight at *
    omega

theorem diff (k n r) : T k (n+1) r - T k n r = T (k+1) n r := by
  induction k generalizing r with
  | zero =>
    simp only [T,gridFrom,card_map,card_sigma,Nat.cast_sum,moves]
    rw [sub_eq_iff_eq_add]
    exact (sum_erase_add _ _ (by simp [follows])).symm
  | succ k ih => simp only [T,← sum_sub_distrib,ih]

noncomputable def F (k) := mk fun n => T k n 0

-- Removing one factor of the denominator takes one finite difference.
theorem shift (m k : ℕ) :
    (1-X)^(m+1)*F k = C (T k 0 0)*(1-X)^m + X*((1-X)^m*F (k+1)) := by
  have e : (1-X)*F k = C (T k 0 0) + X*F (k+1) := by
    ext n
    rw [sub_mul,one_mul,map_sub,map_add,coeff_C]
    cases n <;> simp [F,diff]
  rw [pow_succ,mul_assoc,e]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem starts :
    T 0 0 0 = 1 ∧ T 1 0 0 = 9 ∧ T 2 0 0 = 71 ∧ T 3 0 0 = 293 ∧
    T 4 0 0 = 675 ∧ T 5 0 0 = 951 ∧ T 6 0 0 = 850 ∧ T 7 0 0 = 474 ∧
    T 8 0 0 = 151 ∧ T 9 0 0 = 21 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a202919.main := by
  have g : (1-X)^10 * mk a = X*(1+35*X^2-36*X^3+30*X^4-10*X^5+X^6) := by
    have z : F 10 = 0 := by ext n; simp [F,stop 10 n 0 (by omega)]
    have f : mk a = X*F 0 := by ext n; cases n <;> simp [a,F,T]
    rw [f,mul_left_comm]
    obtain ⟨b,c,d,e,f,g,h,i,j,k⟩ := starts
    iterate 10 rw [shift]
    norm_num [b,c,d,e,f,g,h,i,j,k,z,map_ofNat]
    ring
  refine ⟨?_,g⟩
  intro n hn
  let f := mk a
  have e : (1-X)^10*f = f-C 10*(X^1*f)+C 45*(X^2*f)-C 120*(X^3*f)+C 210*(X^4*f)-
      C 252*(X^5*f)+C 210*(X^6*f)-C 120*(X^7*f)+C 45*(X^8*f)-C 10*(X^9*f)+X^10*f := by
    simp only [map_ofNat]; ring
  have b : (X*(1+35*X^2-36*X^3+30*X^4-10*X^5+X^6) : PowerSeries ℤ) =
      X^1 + C 35*X^3 - C 36*X^4 + C 30*X^5 - C 10*X^6 + X^7 := by
    simp only [map_ofNat]; ring
  have h := congrArg (coeff n) (e.symm.trans (g.trans b))
  simp (disch:=omega) only [f,map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,
    coeff_mk,if_pos,if_neg] at h
  omega
