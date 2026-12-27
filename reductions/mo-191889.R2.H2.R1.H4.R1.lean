import OMAReductions.R_mo_191889_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The twist and conic formulas follow Elkies and Goel, ANTS XV, sections 3 and 4.
-- https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf

namespace OMA.R_mo_191889_R2_H2_R1_H4_R1

open OMA.R_mo_191889_R2_H2_R1 (quartic_norm)

/-- The bounded primitive lattice census. -/
def H1 : Prop :=
  ∀ d m x y : ℕ, 17 ≤ d → Squarefree d → d%16=1 →
    (∀ p : ℕ, p.Prime → p ∣ d → p%8=1) → 89 ≤ m →
    0 < x → x < y → 64 < y → y ≤ 8192 → x%2 ≠ y%2 → x.Coprime y →
    x^4+y^4 ≠ d^3*m^2

/-- The next cofactor has a single signed Gaussian chart. -/
def H2 : Prop :=
  ∀ d x y : ℕ, d ≤ 73054083499 → x.Coprime y → x^4+y^4 ≠ d^3*89^2

/-- The small twists, including the twist at the upper endpoint. -/
def H3 : Prop :=
  ∀ d : ℕ, 17 ≤ d → d ≤ 10000 → Squarefree d → d%16=1 →
    (∀ p : ℕ, p.Prime → p ∣ d → p%8=1) →
    ∀ X Y : ℚ, Y^2 = X^3+(d:ℚ)^2*X →
      ∀ m x y : ℕ, (97 ≤ m ∧ m ≤ 25071676161582496 ∧
        (∀ p : ℕ, p.Prime → p ∣ m → p%8=1) ∧
        ((d^3*m^2)%5=1 ∨ (d^3*m^2)%5=2) ∧
        (d^3*m^2)%13 ∈ ([1,2,3,4,5,6,9,10,12] : List ℕ) ∧
        (d^3*m^2)%29 ∈ ([1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] : List ℕ) ∧
        d^3*m^2 < 3088257489493360278725196965477359217 ∧
        0 < x ∧ x < y ∧ 8192 < y ∧ x ≤ 1114733048 ∧ y ≤ 1325648472 ∧
        x%2 ≠ y%2 ∧ x.Coprime y) →
        X*(y:ℚ)^2 = (d:ℚ)*(x:ℚ)^2 →
        Y*(y:ℚ)^3 = (d:ℚ)^3*(x:ℚ)*(m:ℚ) → False

/-- The large twists as two conics with a common primitive Gaussian parameter. -/
def H4 : Prop :=
  ∀ d m x y : ℕ, 10000 < d → d ≤ 68980024602 → Squarefree d → d%16=1 →
    (∀ p : ℕ, p.Prime → p ∣ d → p%8=1) → (97 ≤ m ∧ m ≤ 25071676161582496 ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p%8=1) ∧
      ((d^3*m^2)%5=1 ∨ (d^3*m^2)%5=2) ∧
      (d^3*m^2)%13 ∈ ([1,2,3,4,5,6,9,10,12] : List ℕ) ∧
      (d^3*m^2)%29 ∈ ([1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] : List ℕ) ∧
      d^3*m^2 < 3088257489493360278725196965477359217 ∧
      0 < x ∧ x < y ∧ 8192 < y ∧ x ≤ 1114733048 ∧ y ≤ 1325648472 ∧
      x%2 ≠ y%2 ∧ x.Coprime y) →
    (∃ a b c t : ℤ, 0 < a ∧ 0 < b ∧ 0 < t ∧
      a^2+b^2=c^2 ∧ a*b=4*(d:ℤ)*t^2) →
    ∀ A Z : GaussianInt, A.norm=d → Z.norm=(d:ℤ)*(m:ℤ) →
      A ∣ Z → IsCoprime Z (star Z) →
      (∀ p : ℕ, p.Prime → p ∣ d →
        ∃ u v : ZMod p, u^2=(A.re:ZMod p) ∧ v^2=(A.im:ZMod p)) →
      (x:ℤ)^2 = A.re*(Z.re^2-Z.im^2)-2*A.im*Z.re*Z.im →
      (y:ℤ)^2 = A.im*(Z.re^2-Z.im^2)+2*A.re*Z.re*Z.im → False

private theorem twist_of_quartic {d m x y : ℕ} (hy : 0 < y)
    (h : x^4+y^4=d^3*m^2) :
    ∃ X Y : ℚ, Y^2=X^3+(d:ℚ)^2*X ∧
      X*(y:ℚ)^2=(d:ℚ)*(x:ℚ)^2 ∧ Y*(y:ℚ)^3=(d:ℚ)^3*(x:ℚ)*(m:ℚ) := by
  have hyq : (y:ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hq : (x:ℚ)^4+(y:ℚ)^4=(d:ℚ)^3*(m:ℚ)^2 := by exact_mod_cast h
  refine ⟨(d:ℚ)*(x:ℚ)^2/(y:ℚ)^2,(d:ℚ)^3*(x:ℚ)*(m:ℚ)/(y:ℚ)^3, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -(d:ℚ)^3*(x:ℚ)^2*hq
  · exact div_mul_cancel₀ _ (pow_ne_zero _ hyq)
  · exact div_mul_cancel₀ _ (pow_ne_zero _ hyq)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 d m x y hd hdmax hsf hd16 hm hmmax hpd hpm h5 h13 h29 hlt
    hx hxy hy hxmax hymax hpar hcop htri A B hA hB hcp hlocal he
  have hn := congrArg Zsqrtd.norm he
  have norm_pow (z : GaussianInt) (n : ℕ) : (z^n).norm=z.norm^n :=
    map_pow (@Zsqrtd.normMonoidHom (-1)) z n
  rw [quartic_norm, Zsqrtd.norm_mul, norm_pow, norm_pow, hA, hB] at hn
  have hN : x^4+y^4=d^3*m^2 := by exact_mod_cast hn
  by_cases hy' : y ≤ 8192
  · exact h1 d m x y hd hsf hd16 hpd hm hx hxy hy hy' hpar hcop hN
  by_cases h89 : m=89
  · subst m
    exact h2 d x y hdmax hcop hN
  have hm97 : 97 ≤ m := by
    by_contra! hm'
    have census : ∀ i : Fin 7, ∃ p ∈ ([2,3,5,7] : List ℕ),
        p.Prime ∧ p ∣ i.val+90 ∧ p%8≠1 := by decide +kernel
    obtain ⟨p,_,pp,pd,p8⟩ := census ⟨m-90,by omega⟩
    have eq : m-90+90=m := by omega
    exact p8 (hpm p pp (eq ▸ pd))
  have box : 97 ≤ m ∧ m ≤ 25071676161582496 ∧
    (∀ p : ℕ, p.Prime → p ∣ m → p%8=1) ∧
    ((d^3*m^2)%5=1 ∨ (d^3*m^2)%5=2) ∧
    (d^3*m^2)%13 ∈ ([1,2,3,4,5,6,9,10,12] : List ℕ) ∧
    (d^3*m^2)%29 ∈ ([1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27] : List ℕ) ∧
    d^3*m^2 < 3088257489493360278725196965477359217 ∧
    0 < x ∧ x < y ∧ 8192 < y ∧ x ≤ 1114733048 ∧ y ≤ 1325648472 ∧
    x%2 ≠ y%2 ∧ x.Coprime y :=
    ⟨hm97,hmmax,hpm,h5,h13,h29,hlt,hx,hxy,by omega,hxmax,hymax,hpar,hcop⟩
  by_cases hd' : d ≤ 10000
  · obtain ⟨X,Y,curve,xx,yy⟩ := twist_of_quartic (hx.trans hxy) hN
    exact h3 d hd hd' hsf hd16 hpd X Y curve m x y box xx yy
  have eq : (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt) = A*(A*B)^2 := he.trans (by ring)
  have re := congrArg Zsqrtd.re eq
  have im := congrArg Zsqrtd.im eq
  simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] at re im
  have hdmax' : d ≤ 68980024602 := by
    by_contra! he'
    have lower := Nat.mul_le_mul (Nat.pow_le_pow_left (show 68980024603 ≤ d by omega) 3) (Nat.pow_le_pow_left hm97 2)
    omega
  apply h4 d m x y (by omega) hdmax' hsf hd16 hpd box htri A (A*B) hA
    (by rw [Zsqrtd.norm_mul,hA,hB]) (dvd_mul_right _ _) hcp hlocal
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination re
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination im

end OMA.R_mo_191889_R2_H2_R1_H4_R1
