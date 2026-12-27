import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

private theorem base_gap {A k r t p q : ℤ}
    (hA : 256 < A) (hk : 0 < k) (hp : 5 ≤ p) (ht : 2 ≤ t) (hkt : k ≤ t)
    (hAp : A < k*p) (hclose : k*p ≤ A+3*k) (hr : 2*p=r+3)
    (h₁ : A*(r+t)=k*p*(r+1)) (h₂ : A*r=k*q*(r+t+1)) :
    False := by
  have hgap : A*(t-1)=(k*p-A)*(r+1) := by linear_combination h₁
  have hr0 : 0 ≤ r+1 := by omega
  have hb := mul_le_mul_of_nonneg_right (show k*p-A ≤ 3*k by omega) hr0
  have hthin : A*(t-1) ≤ 6*k*(p-1) := by nlinarith only [hgap,hb, congrArg (fun z : ℤ => 3*k*z) hr]
  have h12 : 6*k*(p-1) ≤ 12*A := by
    have hmul := mul_le_mul_of_nonneg_left (show p-1 ≤ 2*(p-3) by omega)
      (show 0 ≤ 6*k by omega)
    nlinarith only [hmul,hclose]
  have ht13 : t ≤ 13 := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left (show (12 : ℤ) < t-1 by omega)
      (show 0 < A by omega)
    nlinarith only [hthin,h12,hmul]
  have ht7 : t ≤ 7 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show (7 : ℤ) ≤ t-1 by omega)
      (show 0 ≤ A by omega)
    have h12k : 12*k < A := by omega
    nlinarith only [hmul,h12k,hthin,hclose]
  have hr71 : 71 ≤ r := by
    have hkp := mul_le_mul_of_nonneg_right (show k ≤ 7 by omega) (show 0 ≤ p by omega)
    omega
  have hprod : q*(r+t)*(r+t+1)=p*r*(r+1) := by
    have h : k*(q*(r+t)*(r+t+1)-p*r*(r+1))=0 := by
      linear_combination r*h₁ - (r+t)*h₂
    have := (mul_eq_zero.mp h).resolve_left hk.ne'
    linarith only [this]
  let P := (r+t)*(r+t+1)
  let L := (3*t-5)*r+(2*t-3)*(t+1)
  have hfrac : 2*(t-(p-q))*P=t*L := by
    dsimp [P,L]
    linear_combination 2*hprod - t*(2*r+t+1)*hr
  have hP : 0 < P := mul_pos (by omega) (by omega)
  have hL : 0 < L := add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega))
    (mul_nonneg (by omega) (by omega))
  have hTL : t*L < 2*P := by
    have h₃ := mul_le_mul_of_nonneg_right (show 3*t-5 ≤ 16 by omega) (show 0 ≤ r by omega)
    have h₄ : (2*t-3)*(t+1) ≤ 11*8 := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h₅ : t*L ≤ 7*(16*r+88) := mul_le_mul (by omega) (by dsimp [L]; omega) hL.le (by norm_num)
    have h₆ : r*r ≤ P := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h₇ := mul_le_mul_of_nonneg_right hr71 (show 0 ≤ r by omega)
    nlinarith only [h₅,h₆,h₇,hr71]
  have hpos : 0 < t*L := mul_pos (by omega) hL
  have hdiff : 0 < t-(p-q) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hP.le
    nlinarith only [this,hfrac,hpos]
  have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t-(p-q) by omega) hP.le
  nlinarith only [hmul,hfrac,hTL]

private theorem base_nat {A k X Y p q : ℕ}
    (hA : 256 < A) (hk : 0 < k) (hp : 5 ≤ p) (hY : Y < X)
    (hgap : 2 ≤ k*(X-Y)) (hAp : A < k*p) (hclose : k*p ≤ A+3*k)
    (hr : k*Y=2*p-3) (hAX : A*X=p*(k*Y+1)) (hAY : A*Y=q*(k*X+1)) : False := by
  let r : ℤ := k*(Y : ℤ)
  let t : ℤ := k*((X : ℤ)-Y)
  have hkt : (k : ℤ) ≤ t := by
    have h : (1 : ℤ) ≤ X-Y := by
      have hh : (Y : ℤ) < X := by exact_mod_cast hY
      omega
    simpa only [one_mul,mul_one,t] using
      (mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ k by positivity))
  have ht : (2 : ℤ) ≤ t := by
    dsimp [t]
    rw [← Nat.cast_sub hY.le]
    exact_mod_cast hgap
  have hr' : 2*(p : ℤ)=r+3 := by
    have hh : 3 ≤ 2*p := by omega
    have he : k*Y+3=2*p := by omega
    dsimp [r]
    exact_mod_cast he.symm
  have hAX' : (A : ℤ)*X=p*((k : ℤ)*Y+1) := by exact_mod_cast hAX
  have hAY' : (A : ℤ)*Y=q*((k : ℤ)*X+1) := by exact_mod_cast hAY
  apply base_gap (A := (A : ℤ)) (k := (k : ℤ)) (p := (p : ℤ)) (q := (q : ℤ))
    (by exact_mod_cast hA) (by exact_mod_cast hk) (by exact_mod_cast hp) ht hkt
    (by exact_mod_cast hAp) (by exact_mod_cast hclose) hr'
  · dsimp [r,t]
    linear_combination (k : ℤ)*hAX'
  · dsimp [r,t]
    linear_combination (k : ℤ)*hAY'

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro A k X Y p q hA hk hp hY hgap hAp hclose hr hAX hAY
  exact base_nat hA hk hp hY hgap hAp hclose hr hAX hAY
