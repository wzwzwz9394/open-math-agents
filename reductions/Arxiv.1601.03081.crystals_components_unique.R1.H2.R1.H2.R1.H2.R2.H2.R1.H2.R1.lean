import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! The Vieta partner bounds the determinant and fixes the larger quotient. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

private theorem normalized_product {A k x y m X Y g z : ℕ}
    (hm : 0 < m) (hxy : x ≤ y) (hYX : Y ≤ X)
    (hgm : g*m+x*X=y*Y) (hzm : z*m+x*Y=y*X)
    (hnorm : A*k*m^2*X*Y + (x*y)^2*(X-Y)^2=x*y*(y-x)^2*X*Y+m^2) :
    A*k*X*Y=g*z*x*y+1 := by
  have h₁ : (g : ℤ)*m = y*(Y : ℤ)-x*X := by
    have h : (g : ℤ)*m+x*X=y*Y := by exact_mod_cast hgm
    linarith only [h]
  have h₂ : (z : ℤ)*m = y*(X : ℤ)-x*Y := by
    have h : (z : ℤ)*m+x*Y=y*X := by exact_mod_cast hzm
    linarith only [h]
  have he : (A : ℤ)*k*m^2*X*Y + ((x : ℤ)*y)^2*((X : ℤ)-Y)^2 =
      x*y*((y : ℤ)-x)^2*X*Y+m^2 := by
    rw [← Nat.cast_sub hxy, ← Nat.cast_sub hYX]
    exact_mod_cast hnorm
  have hprod : ((A : ℤ)*k*X*Y-(g : ℤ)*z*x*y-1)*(m : ℤ)^2=0 := by
    calc
      _ = (A : ℤ)*k*m^2*X*Y-((g : ℤ)*m)*((z : ℤ)*m)*x*y-m^2 := by ring
      _ = 0 := by rw [h₁,h₂]; linear_combination he
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ hmZ)
  exact_mod_cast (show (A : ℤ)*k*X*Y=(g : ℤ)*z*x*y+1 by linarith only [hh])

private theorem normalized_sums {A x y m X Y g z : ℕ}
    (hm : 0 < m) (hsq : A*m+x^2=y^2)
    (hgm : g*m+x*X=y*Y) (hzm : z*m+x*Y=y*X) :
    A*X=g*x+y*z ∧ A*Y=g*y+x*z := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hm
    linear_combination X*hsq - x*hgm - y*hzm
  · apply Nat.eq_of_mul_eq_mul_left hm
    linear_combination Y*hsq - y*hgm - x*hzm

private theorem square_from_pair {D U a b n : ℕ}
    (hs : a+b=2*(D*U)) (hp : a*b=n) (ho : a ≤ b) :
    ((D*U)-a)^2+n = (D*U)^2 := by
  have ha : a ≤ D*U := by omega
  let d := D*U-a
  have han : d+a=D*U := Nat.sub_add_cancel ha
  have hb : b=a+2*d := by omega
  have hn : n+d^2 = (D*U)^2 := by
    rw [← hp,hb,← han]
    ring
  exact (add_comm (d^2) n).trans hn

private theorem vieta_bound {a b r p : ℕ}
    (ha : 1 < a) (hab : a ≤ b) (hoa : Odd a) (hob : Odd b)
    (hp : 5 ≤ p) (hr : a*b+1=r*(a+b)) (hs : a+b=p*(r+1)) :
    r=2*p-3 ∨ 2*p ≤ r := by
  obtain ⟨i,hi⟩ := hoa
  obtain ⟨j,hj⟩ := hob
  let u : ℤ := (i : ℤ)+1
  let v : ℤ := (j : ℤ)+1
  have hua : (a : ℤ)=2*u-1 := by
    have hh : (a : ℤ)=2*(i : ℤ)+1 := by exact_mod_cast hi
    dsimp [u]
    linarith only [hh]
  have hvb : (b : ℤ)=2*v-1 := by
    have hh : (b : ℤ)=2*(j : ℤ)+1 := by exact_mod_cast hj
    dsimp [v]
    linarith only [hh]
  have ha' : (1 : ℤ) < a := by exact_mod_cast ha
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have huv : u ≤ v := by omega
  have hu : 1 < u := by omega
  have hv : 1 < v := hu.trans_le huv
  have hR : (a : ℤ)*b+1=(r : ℤ)*(a+b) := by exact_mod_cast hr
  have hS : (a : ℤ)+b=(p : ℤ)*(r+1) := by exact_mod_cast hs
  have hsquare : ((a : ℤ)+b)^2=p*((a : ℤ)*b+a+b+1) := by
    calc
      _ = ((p : ℤ)*(r+1))*((a : ℤ)+b) := by rw [← hS]; ring
      _ = _ := by rw [show (a : ℤ)*b+a+b+1=(r+1)*(a+b) by linear_combination hR]; ring
  have hvsq : (u+v-1)^2=(p : ℤ)*u*v := by
    rw [hua,hvb] at hsquare
    nlinarith only [hsquare]
  let w := ((p : ℤ)-2)*u+2-v
  have hw : v*w=(u-1)^2 := by dsimp [w]; linear_combination -hvsq
  have hwpos : 0 < w := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v by omega) hh
    nlinarith only [this, hw, sq_pos_of_pos (show 0 < u-1 by omega)]
  have hw1 : (v-1)*(w-1)=u*(u-p) := by
    dsimp [w] at hw ⊢
    linear_combination hw
  by_cases hwone : w=1
  · have hpu : (p : ℤ)=u := by
      rw [hwone,sub_self,mul_zero] at hw1
      have := (mul_eq_zero.mp hw1.symm).resolve_left (show u ≠ 0 by omega)
      omega
    have hrv : (r : ℤ)=2*p-3 := by
      have hvs : 2*(u+v-1)=(p : ℤ)*(r+1) := by linarith only [hua,hvb,hS]
      have hval : v*(1 : ℤ)=(u-1)^2 := hwone ▸ hw
      have hh : u*((r : ℤ)-(2*u-3))=0 := by
        rw [hpu] at hvs
        linear_combination -hvs+2*hval
      have := (mul_eq_zero.mp hh).resolve_left (show u ≠ 0 by omega)
      omega
    left
    have he : r+3=2*p := by exact_mod_cast (show (r : ℤ)+3=2*p by omega)
    omega
  · have hw2 : 2 ≤ w := by omega
    have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast hp
    have hpu : (p : ℤ) < u := by
      have hh : 0 < (v-1)*(w-1) := mul_pos (by omega) (by omega)
      by_contra! hh'
      rw [hw1] at hh
      exact (not_le_of_gt hh) (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
    have hvw := mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ w-2 by omega)
    have hbound : 2*(p : ℤ) ≤ u+2 := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_right (show u+3 ≤ 2*(p : ℤ) by omega)
        (show 0 ≤ u by omega)
      have hsum : v+w=((p : ℤ)-2)*u+2 := by dsimp [w]; ring
      nlinarith only [hvw,hw,hsum,hmul,hpu,hp5]
    let S : ℤ := (a : ℤ)+b
    have hSpos : 0 < S := by dsimp [S]; omega
    have hthin : 3*(a : ℤ) < S := by
      by_contra! hh
      have hsecond : 0 ≤ 2*S-3*(a : ℤ) := by dsimp [S]; omega
      have hAB := mul_nonneg (sub_nonneg.mpr hh) hsecond
      have hAB0 : 0 ≤ (a : ℤ)*b := by positivity
      have hSQ := mul_nonneg (show 0 ≤ (p : ℤ)-5 by omega)
        (show 0 ≤ (a : ℤ)*b+a+b+1 by positivity)
      dsimp [S] at hAB
      nlinarith only [hAB,hAB0,hSQ,hsquare,ha',hab']
    have haR : 2*(a : ℤ) < 3*(r : ℤ) := by
      by_contra! hh
      have hmul := mul_le_mul_of_nonneg_right hh hSpos.le
      have hpos := mul_pos (show 0 < (a : ℤ) by omega) (sub_pos.mpr hthin)
      dsimp [S] at hmul hpos
      nlinarith only [hmul,hpos,hR]
    right
    exact_mod_cast (show 2*(p : ℤ) ≤ r by omega)

private theorem determinant {A k X Y p q : ℕ}
    (hAX : A*X=p*(k*Y+1)) (hAY : A*Y=q*(k*X+1))
    (hU : 0 < p*(A+k*q)) :
    p*q*k^2 < A^2 ∧
      (A^2-p*q*k^2)*X=p*(A+k*q) ∧ (A^2-p*q*k^2)*Y=q*(A+k*p) := by
  have hU' : A^2*X=p*q*k^2*X+p*(A+k*q) := by
    linear_combination A*hAX + (p*k)*hAY
  have hV' : A^2*Y=p*q*k^2*Y+q*(A+k*p) := by
    linear_combination A*hAY + (q*k)*hAX
  have hdet : p*q*k^2 < A^2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_right X h
    omega
  have hsub := Nat.sub_add_cancel hdet.le
  refine ⟨hdet, ?_, ?_⟩
  · linear_combination hU' + X*hsub
  · linear_combination hV' + Y*hsub

private theorem determinant_bounds {A e k X Y p q : ℕ}
    (hA : 0 < A) (hk : 0 < k) (_hY : 0 < Y) (hYX : Y < X)
    (hp : 5 ≤ p) (hq : 4 ≤ q) (hgap : 2 ≤ k*(X-Y))
    (hAX : A*X=p*(k*Y+1)) (hAY : A*Y=q*(k*X+1)) (hV : e*Y=q*(A+k*p))
    (hcases : k*Y=2*p-3 ∨ 2*p ≤ k*Y) :
    k*q < A ∧ A < k*p ∧ e < 2*(q*k^2) ∧ (q*k^2 ≤ e → k*Y=2*p-3) := by
  have hqA : k*q < A := by
    have hYX' := Nat.mul_lt_mul_of_pos_left hYX hA
    have hlt : (k*q)*X < A*X := by
      rw [hAY] at hYX'
      nlinarith only [hYX',hq]
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hAp : A < k*p := by
    have hstep : k*Y+1 < k*X := by
      have he := Nat.sub_add_cancel hYX.le
      have h := congrArg (fun w : ℕ => k*w) he
      simp only [mul_add] at h
      omega
    have hlt := Nat.mul_lt_mul_of_pos_left hstep (show 0 < p by omega)
    rw [← hAX,show p*(k*X)=(k*p)*X by ring] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have heR : e*(k*Y) < (2*p)*(q*k^2) := calc
    _ = (k*q)*(A+k*p) := by rw [show e*(k*Y)=k*(e*Y) by ring,hV]; ring
    _ < (k*q)*(k*p+k*p) := Nat.mul_lt_mul_of_pos_left (by omega)
      (Nat.mul_pos hk (by omega))
    _ = _ := by ring
  have hpr : p ≤ k*Y := by rcases hcases with h|h <;> omega
  have htwo : e < 2*(q*k^2) := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_right (k*Y) hh
    have h₂ := Nat.mul_le_mul_left (2*(q*k^2)) hpr
    rw [show 2*(q*k^2)*p=(2*p)*(q*k^2) by ring] at h₂
    omega
  refine ⟨hqA,hAp,htwo,?_⟩
  intro he
  rcases hcases with h | h
  · exact h
  · have h₁ := Nat.mul_le_mul_right (k*Y) he
    have h₂ := Nat.mul_le_mul_left (q*k^2) h
    rw [mul_comm (q*k^2) (2*p)] at h₂
    omega

private theorem quotient_from_remainder {A M p : ℕ}
    (hdet : p*M < A^2) (he : A^2-p*M < M) :
    p=(A^2-1)/M := by
  have hsplit : A^2-1=(A^2-p*M-1)+M*p := by rw [mul_comm M p]; omega
  have hlt : A^2-p*M-1 < M := by omega
  rw [hsplit,Nat.add_mul_div_left _ _ (show 0 < M by omega),Nat.div_eq_of_lt hlt,zero_add]
private def Candidate (D k p q : ℕ) : Prop :=
  let A := 2*D
  let e := A^2-p*q*k^2
  let u := p*(A+k*q)
  let v := q*(A+k*p)
  let X := u/e
  let Y := v/e
  let s := D*X
  let t := D*Y
  let n := A*k*X*Y-1
  let R := (s^2-n).sqrt
  let T := (t^2-n).sqrt
  let a := s-R
  let b := t-T
  let g := a.gcd b
  0 < e ∧ e < 2*(q*k^2) ∧ u%e=0 ∧ v%e=0 ∧ X.Coprime Y ∧
    p ≤ k*Y ∧ 2 ≤ k*(X-Y) ∧ R^2+n=s^2 ∧ T^2+n=t^2 ∧
    1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2

def H1 : Prop :=
  ∀ k p q : ℕ, k%2=1 → 4 ≤ q → q < p → k*q < 258 → ¬ Candidate 129 k p q

def H2 : Prop :=
  ∀ A k X Y p q : ℕ, 256 < A → 0 < k → 5 ≤ p → Y < X →
    2 ≤ k*(X-Y) → A < k*p → k*p ≤ A+3*k → k*Y=2*p-3 →
    A*X=p*(k*Y+1) → A*Y=q*(k*X+1) → False

def H3 : Prop :=
  ∀ D k q : ℕ, 129 < D → k%2=1 → 4 ≤ q → k*q < 2*D →
    let p := ((2*D)^2-1)/(q*k^2)
    q < p → ¬ IsSquare (p*q) → ¬ Candidate D k p q

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro hfinite hbase htop
  intro D k x y m X Y p q g z hD hk hx hy hxy hxo hyo hcop hm hsq
    hY hYX hXY hq hqp hns _ hgap hAX hAY hg horder _ _ hgm hzm _ hnorm
  let A := 2*D
  change A*m+x^2=y^2 at hsq
  change A*X=p*(k*Y+1) at hAX
  change A*Y=q*(k*X+1) at hAY
  change A*k*m^2*X*Y + (x*y)^2*(X-Y)^2=x*y*(y-x)^2*X*Y+m^2 at hnorm
  have hA : 0 < A := by dsimp [A]; omega
  have hk0 : 0 < k := by omega
  have hg0 : 0 < g := by omega
  have hp : 5 ≤ p := by omega
  have hprod := normalized_product hm hxy.le hYX.le hgm hzm hnorm
  obtain ⟨hS,hT⟩ := normalized_sums hm hsq hgm hzm
  have hs : g*x+y*z=2*(D*X) := by rw [← hS]; dsimp [A]; ring
  have ht : g*y+x*z=2*(D*Y) := by rw [← hT]; dsimp [A]; ring
  let n := A*k*X*Y-1
  have hn : n=g*z*x*y := by omega
  have hpn : (g*x)*(y*z)=n := by rw [hn]; ring
  have hqn : (g*y)*(x*z)=n := by rw [hn]; ring
  have ha : g*x ≤ y*z := calc
    _ ≤ g*y := Nat.mul_le_mul_left _ hxy.le
    _ ≤ x*z := horder
    _ ≤ y*z := Nat.mul_le_mul_right _ hxy.le
  have ha1 : 1 < g*x := hg.trans_le
    (by simpa using Nat.mul_le_mul_left g (show 1 ≤ x by omega))
  have hnOdd : Odd n := by
    have hEven : n+1=2*(D*k*X*Y) := by
      rw [hn,← hprod]
      dsimp [A]
      ring
    exact ⟨D*k*X*Y-1,by omega⟩
  have hOdd : Odd ((g*x)*(y*z)) := by rwa [hpn]
  have hr : (g*x)*(y*z)+1=(k*Y)*(g*x+y*z) := by
    rw [hpn,hn,← hprod,← hS]
    ring
  have hcases := vieta_bound ha1 ha (Nat.Odd.of_mul_left hOdd)
    (Nat.Odd.of_mul_right hOdd) hp hr (hS.symm.trans hAX)
  obtain ⟨hdet,hU,hV⟩ := determinant hAX hAY
    (Nat.mul_pos (by omega) (by omega))
  let e := A^2-p*q*k^2
  change e*X=p*(A+k*q) at hU
  change e*Y=q*(A+k*p) at hV
  have he : 0 < e := Nat.sub_pos_of_lt hdet
  obtain ⟨hkq,hAp,hetwo,hcase⟩ :=
    determinant_bounds hA hk0 hY hYX hp hq hgap hAX hAY hV hcases
  have hpr : p ≤ k*Y := by rcases hcases with h|h <;> omega
  have haS : g*x ≤ D*X := by omega
  have hbS : g*y ≤ D*Y := by omega
  have hR := square_from_pair hs hpn ha
  have hT := square_from_pair ht hqn horder
  have hdisc : (D*X)^2-n=(D*X-g*x)^2 := by omega
  have hdisc' : (D*Y)^2-n=(D*Y-g*y)^2 := by omega
  have haR : D*X-(D*X-g*x)=g*x := by omega
  have hbR : D*Y-(D*Y-g*y)=g*y := by omega
  have hgcd : (g*x).gcd (g*y)=g := by rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]
  have hxg : (g*x)/g=x := Nat.mul_div_cancel_left _ hg0
  have hyg : (g*y)/g=y := Nat.mul_div_cancel_left _ hg0
  have hdiff : A ∣ y^2-x^2 := ⟨m,by omega⟩
  have hC : Candidate D k p q := by
    change 0 < e ∧ e < 2*(q*k^2) ∧ p*(A+k*q)%e=0 ∧ q*(A+k*p)%e=0 ∧ _
    rw [← hU,← hV,Nat.mul_div_cancel_left _ he,Nat.mul_div_cancel_left _ he]
    rw [hdisc,hdisc',Nat.sqrt_eq',Nat.sqrt_eq',haR,hbR,hgcd,hxg,hyg]
    exact ⟨he,hetwo,by simp,by simp,hXY,hpr,hgap,hR,hT,hg,
      by simpa [mul_comm] using Nat.mul_le_mul_left g hx,
      Nat.mul_lt_mul_of_pos_left hxy hg0,hdiff⟩
  by_cases hsmall : D=129
  · subst D
    exact hfinite k p q hk hq hqp hkq hC
  by_cases hlarge : q*k^2 ≤ e
  · have hr' := hcase hlarge
    have hmul := Nat.mul_le_mul_right (k*Y) hlarge
    have heR : e*(k*Y)=(k*q)*(A+k*p) := by
      rw [show e*(k*Y)=k*(e*Y) by ring,hV]
      ring
    rw [heR,show q*k^2*(k*Y)=(k*q)*(k*(k*Y)) by ring] at hmul
    have hle := Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hk0 (show 0 < q by omega))
    have hh : k*Y+3=2*p := by omega
    have hh' := congrArg (fun u : ℕ => k*u) hh
    simp only [mul_add] at hh'
    rw [show k*(2*p)=2*(k*p) by ring] at hh'
    have hclose : k*p ≤ A+3*k := by omega
    apply hbase A k X Y p q (by dsimp [A]; omega) hk0 hp hYX hgap hAp hclose hr' hAX hAY
  · have hp' : p=(A^2-1)/(q*k^2) := by
      rw [mul_assoc] at hdet
      apply quotient_from_remainder hdet
      simpa [e,mul_assoc] using lt_of_not_ge hlarge
    exact htop D k q (by omega) hk hq hkq (hp' ▸ hqp) (hp' ▸ hns) (hp' ▸ hC)

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
