import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

private theorem lift_pair (p : ℕ) (hp : 4 ≤ p) (u : ℕ) :
    ∀ v : ℕ, 1 ≤ u → u ≤ v → ((u : ℤ)+v-1)^2=(p : ℤ)*u*v →
      ∃ m l : ℤ, 0 < m ∧ 0 < l ∧ m^2+p*l^2=1+p*m*l ∧
        (((u : ℤ)=m^2 ∧ (v : ℤ)=p*l^2) ∨ ((u : ℤ)=p*l^2 ∧ (v : ℤ)=m^2)) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv hEq
    have hpZ : (4 : ℤ) ≤ p := by exact_mod_cast hp
    have hvZ : (0 : ℤ) < v := by exact_mod_cast (show 0 < v by omega)
    by_cases hOne : u=1
    · subst u
      have hProd : (v : ℤ)*((v : ℤ)-p)=0 := by
        push_cast at hEq
        linear_combination hEq
      have hV : (v : ℤ)=p := sub_eq_zero.mp
        ((mul_eq_zero.mp hProd).resolve_left hvZ.ne')
      exact ⟨1,1,by norm_num,by norm_num,by ring,Or.inl ⟨by norm_num,by simpa using hV⟩⟩
    have huZ : (2 : ℤ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
    have huvZ : (u : ℤ) ≤ v := by exact_mod_cast huv
    let z : ℤ := ((p : ℤ)-2)*u+2-v
    have hProd : (v : ℤ)*z=((u : ℤ)-1)^2 := by
      dsimp [z]
      linear_combination -hEq
    have hz : 0 < z := by
      by_contra! hn
      have hle := mul_nonpos_of_nonneg_of_nonpos hvZ.le hn
      rw [hProd] at hle
      exact (not_lt_of_ge hle) (sq_pos_of_pos (by omega))
    have hzu : z < u := by
      have hs : ((u : ℤ)-1)^2 < (u : ℤ)*u := by nlinarith only [huZ]
      have ht := hs.trans_le (mul_le_mul_of_nonneg_right huvZ (by omega : (0 : ℤ) ≤ u))
      rw [← hProd] at ht
      exact lt_of_mul_lt_mul_left ht hvZ.le
    have hzN : (z.toNat : ℤ)=z := Int.toNat_of_nonneg hz.le
    have hzpos : 1 ≤ z.toNat := by omega
    have hznlt : z.toNat < u := by exact_mod_cast (show (z.toNat : ℤ)<u by rwa [hzN])
    have hJump : ((z.toNat : ℤ)+u-1)^2=(p : ℤ)*z.toNat*u := by
      rw [hzN]
      dsimp [z]
      linear_combination hEq
    obtain ⟨m,l,hm,hl,hNorm,hshape⟩ := ih z.toNat hznlt u hzpos hznlt.le hJump
    have hV : (v : ℤ)=((p : ℤ)-2)*u+2-z := by dsimp [z]; ring
    rcases hshape with ⟨hzM, huL⟩ | ⟨hzL, huM⟩
    · rw [hzN] at hzM
      let M := (p : ℤ)*l-m
      have hLsq : (1 : ℤ) ≤ l^2 := by nlinarith only [show 1 ≤ l by omega, sq_nonneg (l-1)]
      have hPL : (4 : ℤ) ≤ (p : ℤ)*l^2 := by
        simpa using mul_le_mul hpZ hLsq (by norm_num : (0 : ℤ) ≤ 1) (by omega : (0 : ℤ) ≤ p)
      have hMp : 0 < M := by
        have h : 0 < M*m := by dsimp [M]; nlinarith only [hNorm,hPL]
        exact pos_of_mul_pos_left h hm.le
      refine ⟨M,l,hMp,hl,?_,Or.inr ⟨huL,?_⟩⟩
      · dsimp [M]
        linear_combination hNorm
      · rw [hV,hzM,huL]
        dsimp [M]
        linear_combination -2*hNorm
    · rw [hzN] at hzL
      let L := m-l
      have hL : 0 < L := by
        have h : 0 < ((p : ℤ)*l)*L := by dsimp [L]; nlinarith only [hNorm,huZ,huM]
        exact pos_of_mul_pos_right h (by positivity)
      refine ⟨m,L,hm,hL,?_,Or.inl ⟨huM,?_⟩⟩
      · dsimp [L]
        linear_combination hNorm
      · rw [hV,hzL,huM]
        dsimp [L]
        linear_combination -2*hNorm

-- A Vieta pair has one square and one parameter times a square.
private def Lower (p m l a : ℕ) : Prop :=
  (a+1=2*m^2 ∧ m^2 ≤ p*l^2) ∨ (a+1=2*p*l^2 ∧ p*l^2 ≤ m^2)

private theorem lift_lower {p r a c : ℕ} (hp : 4 ≤ p) (haa : Odd a) (hcc : Odd c)
    (ho : a ≤ c) (hs : a+c=p*(r+1)) (hn : a*c+1=r*(a+c)) :
    ∃ m l : ℕ, 0 < m ∧ 0 < l ∧ m^2+p*l^2=1+p*m*l ∧ r+1=2*m*l ∧
      Lower p m l a := by
  obtain ⟨i,hi⟩ := haa
  obtain ⟨j,hj⟩ := hcc
  let u := i+1
  let v := j+1
  have hu : (a : ℤ)+1=2*(u : ℤ) := by
    have h : (a : ℤ)=2*(i : ℤ)+1 := by exact_mod_cast hi
    simp only [u, Nat.cast_add, Nat.cast_one]
    omega
  have hv : (c : ℤ)+1=2*(v : ℤ) := by
    have h : (c : ℤ)=2*(j : ℤ)+1 := by exact_mod_cast hj
    simp only [v, Nat.cast_add, Nat.cast_one]
    omega
  have hsZ : (a : ℤ)+c=p*((r : ℤ)+1) := by exact_mod_cast hs
  have hnZ : (a : ℤ)*c+1=r*((a : ℤ)+c) := by exact_mod_cast hn
  have hpZ : (4 : ℤ) ≤ p := by exact_mod_cast hp
  have hSum : 2*((u : ℤ)+v-1)=p*((r : ℤ)+1) := by linarith only [hu,hv,hsZ]
  have hEq : ((u : ℤ)+v-1)^2=(p : ℤ)*u*v := by
    have ha : (a : ℤ)=2*(u : ℤ)-1 := by omega
    have hc : (c : ℤ)=2*(v : ℤ)-1 := by omega
    have hM : ((a : ℤ)+1)*(c+1)=((r : ℤ)+1)*(a+c) := by linear_combination hnZ
    rw [ha,hc] at hM
    have hFour : 4*((u : ℤ)+v-1)^2=4*(p : ℤ)*u*v := by
      linear_combination -(p : ℤ)*hM + (2*((u : ℤ)+v-1))*hSum
    nlinarith only [hFour]
  obtain ⟨m,l,hm,hl,hNorm,hShape⟩ := lift_pair p hp u v
    (by dsimp [u]; omega) (by dsimp [u,v]; omega) hEq
  have hs' : (u : ℤ)+v=m^2+p*l^2 := by
    rcases hShape with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂]; ring
  have hr : (r : ℤ)+1=2*m*l := by
    have hProd : (p : ℤ)*(((r : ℤ)+1)-2*m*l)=0 := by
      linear_combination -hSum+2*hs'+2*hNorm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (by omega))
  have hmN : (m.toNat : ℤ)=m := Int.toNat_of_nonneg hm.le
  have hlN : (l.toNat : ℤ)=l := Int.toNat_of_nonneg hl.le
  refine ⟨m.toNat,l.toNat,by omega,by omega,?_,?_,?_⟩
  · exact_mod_cast (show (m.toNat : ℤ)^2+(p : ℤ)*(l.toNat : ℤ)^2=
      1+(p : ℤ)*(m.toNat : ℤ)*(l.toNat : ℤ) by rwa [hmN,hlN])
  · exact_mod_cast (show (r : ℤ)+1=2*(m.toNat : ℤ)*(l.toNat : ℤ) by rwa [hmN,hlN])
  · have hUV : (u : ℤ) ≤ v := by
      have hOrder : (a : ℤ) ≤ c := by exact_mod_cast ho
      omega
    unfold Lower
    rcases hShape with ⟨h,h'⟩ | ⟨h,h'⟩
    · left
      constructor
      · exact_mod_cast (show (a : ℤ)+1=2*(m.toNat : ℤ)^2 by rw [hmN,hu,h])
      · exact_mod_cast (show (m.toNat : ℤ)^2 ≤ (p : ℤ)*(l.toNat : ℤ)^2 by
          rwa [hmN,hlN,← h,← h'])
    · right
      constructor
      · exact_mod_cast (show (a : ℤ)+1=2*(p : ℤ)*(l.toNat : ℤ)^2 by rw [hlN,hu,h]; ring)
      · exact_mod_cast (show (p : ℤ)*(l.toNat : ℤ)^2 ≤ (m.toNat : ℤ)^2 by
          rwa [hmN,hlN,← h,← h'])

private theorem factor_split {s R n : ℕ} (h : R^2+n=s^2) :
    s-R ≤ s+R ∧ (s-R)+(s+R)=2*s ∧ (s-R)*(s+R)=n := by
  have hle : R ≤ s := by
    by_contra! hlt
    have ht := Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0)
    omega
  have hsum := Nat.sub_add_cancel hle
  refine ⟨by omega, by omega, ?_⟩
  linear_combination -h + (s+R)*hsum

private theorem recover_equations {A e k X Y p q : ℕ} (he : 0 < e)
    (hdet : e+p*(q*k^2)=A^2) (hu : e*X=p*(A+k*q)) (hv : e*Y=q*(A+k*p)) :
    A*X=p*(k*Y+1) ∧ A*Y=q*(k*X+1) := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left he
    linear_combination A*hu - (p*k)*hv - p*hdet
  · apply Nat.eq_of_mul_eq_mul_left he
    linear_combination A*hv - (q*k)*hu - q*hdet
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

-- Recover the two common divisors from the sums and cofactors.
private def Bounds (p q r s a b : ℕ) : Prop :=
  let A := (p*(r+1)).gcd (q*(s+1))
  let k := r.gcd s
  let g := a.gcd b
  262 ≤ A ∧ Even A ∧ k%2=1 ∧ 4 ≤ q ∧ q < p ∧ ¬ IsSquare (p*q) ∧
    k*q < A ∧ 0 < A^2-p*q*k^2 ∧ A^2-p*q*k^2 ≤ q*k^2 ∧
    p ≤ r ∧ 2 ≤ s-r ∧ p*r*(r+1)=q*s*(s+1) ∧
    1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2

private def Lift (p r m l : ℕ) : Prop :=
  0 < m ∧ 0 < l ∧ m^2+p*l^2=1+p*m*l ∧ r+1=2*m*l

private theorem norm_gap {p m l : ℤ} (hp : 5 ≤ p) (hm : 0 < m) (hl : 2 ≤ l)
    (h : m^2+p*l^2=1+p*m*l) : p-2 ≤ l ∧ l < m := by
  have hPL : 0 < p*l := mul_pos (by omega) (by omega)
  have hml : l < m := by
    by_contra! hle
    by_cases h1 : m=1
    · have hneg := mul_neg_of_pos_of_neg hPL (show m-l < 0 by omega)
      nlinarith only [h,h1,hneg]
    · have hn := mul_nonpos_of_nonneg_of_nonpos hPL.le (sub_nonpos.mpr hle)
      have hsq := sq_pos_of_pos (show 0 < m-1 by omega)
      nlinarith only [h,hn,hsq,hm]
  let u := m-l
  let v := (p-1)*l-m
  have hu : 0 < u := sub_pos.mpr hml
  have huv : u*v=l^2-1 := by dsimp [u,v]; linear_combination -h
  have hv : 0 < v := by
    apply pos_of_mul_pos_right _ hu.le
    rw [huv]
    nlinarith only [hl,sq_nonneg (l-2)]
  have hprod : (u-1)*(v-1)=l*(l-(p-2)) := by
    dsimp only [u,v] at huv ⊢
    linear_combination huv
  have hnon : 0 ≤ (u-1)*(v-1) := mul_nonneg (by omega) (by omega)
  rw [hprod] at hnon
  exact ⟨by
    by_contra! hs
    exact (not_lt_of_ge hnon) (mul_neg_of_pos_of_neg (by omega) (by omega)), hml⟩

private theorem deep_one {A p q e r m l : ℤ}
    (hp : 5 ≤ p) (hq : 4 ≤ q) (hqa : q < A) (hAp : A < p) (he : 0 < e)
    (hcof : e*r=q*(A+p)) (hm : 0 < m) (hl : 2 ≤ l)
    (hNorm : m^2+p*l^2=1+p*m*l) (hr : r+1=2*m*l) : False := by
  obtain ⟨hlp,hml⟩ := norm_gap hp hm hl hNorm
  have hmin := mul_le_mul (show p-1 ≤ m by omega) hlp (by omega : 0 ≤ p-2) hm.le
  have hrmin : 2*(p-1)*(p-2)-1 ≤ r := by nlinarith only [hr,hmin]
  have hr0 : 0 ≤ r := by nlinarith only [hr,mul_pos hm (show 0 < l by omega)]
  have hmax : e*r ≤ (p-2)*(2*p-1) := by
    rw [hcof]
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have he1 : e=1 := by
    by_contra! hn
    have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ e by omega) hr0
    nlinarith only [h₂,hrmin,hmax,hp,sq_nonneg (p-5)]
  have hqp : q=p-2 := by
    by_contra! hn
    have ht : q*(A+p) ≤ (p-3)*(2*p-1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    rw [he1,one_mul] at hcof
    nlinarith only [ht,hcof,hrmin,hp]
  have hA : A=p-1 := by omega
  have hrExact : 2*m*l=(p-1)*(2*p-3) := by
    rw [he1,one_mul,hqp,hA] at hcof
    linear_combination -hr+hcof
  have hlEq : l=p-2 := by
    by_contra! hn
    have ht := mul_le_mul (show p ≤ m by omega) (show p-1 ≤ l by omega)
      (show 0 ≤ p-1 by omega) hm.le
    nlinarith only [ht,hrExact,hp]
  have hmEq : m=p-1 := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_right (show p ≤ m by omega) (show 0 ≤ p-2 by omega)
    rw [hlEq] at hrExact
    nlinarith only [ht,hrExact,hp]
  rw [hmEq,hlEq] at hrExact
  nlinarith only [hrExact,hp]

private theorem cubic_coordinates {p r m : ℕ} (hp : 4 ≤ p) (hpr : p ≤ r)
    (hNorm : m^2+p=1+p*m) (hr : r+1=2*m) :
    m=p-1 ∧ r=2*p-3 := by
  have hpZ : (4 : ℤ) ≤ p := by exact_mod_cast hp
  have hh : (m : ℤ)^2+p=1+(p : ℤ)*m := by exact_mod_cast hNorm
  have hprod : ((m : ℤ)-1)*((m : ℤ)-((p : ℤ)-1))=0 := by linear_combination hh
  rcases mul_eq_zero.mp hprod with h | h
  · omega
  · constructor <;> omega

private theorem deep_determinant {A p q e r m l k : ℤ}
    (hp : 5 ≤ p) (hq : 0 < q) (hqp : q < p) (hk : 0 < k) (hAp : A < k*p)
    (hcof : e*r=(k*q)*(A+k*p)) (hm : 0 < m) (hl : 2 ≤ l)
    (hNorm : m^2+p*l^2=1+p*m*l) (hr : r+1=2*m*l) : e < 2*k^2 := by
  obtain ⟨hlp,hml⟩ := norm_gap hp hm hl hNorm
  have hmin := mul_le_mul (show p-1 ≤ m by omega) hlp (by omega : 0 ≤ p-2) hm.le
  have hmax := mul_le_mul_of_nonneg_right (show q ≤ p-1 by omega) (show 0 ≤ p by omega)
  have hqr : q*p ≤ r := by
    nlinarith only [hmin,hmax,hr,hp,sq_nonneg (p-5)]
  have hlt : e*r < (2*k^2)*r := calc
    _ = (k*q)*(A+k*p) := hcof
    _ < (k*q)*(2*(k*p)) := mul_lt_mul_of_pos_left (by linarith only [hAp]) (mul_pos hk hq)
    _ = (2*k^2)*(q*p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqr (by positivity)
  have hr0 : 0 ≤ r := le_trans (mul_nonneg hq.le (by omega)) hqr
  exact lt_of_mul_lt_mul_right hlt hr0

private theorem cubic_no_coprime {A p q k L : ℤ} (hA : 262 ≤ A) (hk : 0 < k)
    (hL : 0 < L) (hp : 5 ≤ p) (hq : 4 ≤ q) (hAL : A*L=2*(p-1))
    (hQ : A*(2*p-3)=(k*q)*(p*(k*L)+1)) : False := by
  let t := k*L
  let C := 3*t+2
  let Z := p*t+1
  let W := 2*A-t*(k*q)
  have ht : 0 < t := mul_pos hk hL
  have hC : 0 < C := by dsimp [C]; omega
  have hZ : A*C=Z*W := by dsimp [C,Z,W,t]; linear_combination -(k*L)*hQ
  have hConst : 2*(t+1)*C=Z*(2*C-L*t*W) := by
    calc
      _ = 2*Z*C-(A*C)*(L*t) := by
        dsimp only [Z]
        linear_combination (t*C)*hAL
      _ = _ := by rw [hZ]; ring
  have hPos : 0 < 2*(t+1)*C := mul_pos (mul_pos (by decide) (by omega)) hC
  have hCd : Z ≤ 2*(t+1)*C := Int.le_of_dvd hPos ⟨_,hConst⟩
  have hprod : (p-6*t-10)*t ≤ 3 := by dsimp only [Z,C] at hCd; nlinarith only [hCd]
  have hpBound : p ≤ 6*t+13 := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ p-6*t-10 by omega) ht.le
    nlinarith only [hh,hprod,ht]
  have hScaled : 2*(p-1)*(2*p-3)=t*q*Z := by
    dsimp only [t,Z]
    linear_combination L*hQ-(2*p-3)*hAL
  have hp0 : 0 < p := by omega
  have hLower : (4*p)*t^2 ≤ t*q*Z := calc
    _ = (4*t)*(p*t) := by ring
    _ ≤ _ := mul_le_mul
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hq ht.le)
      (by dsimp [Z]; omega) (mul_nonneg hp0.le ht.le) (mul_nonneg ht.le (by omega))
  have hUpper : 2*(p-1)*(2*p-3) < (4*p)*p := by nlinarith only [hp]
  have htSq : t^2 < p := lt_of_mul_lt_mul_left
    ((hLower.trans_eq hScaled.symm).trans_lt hUpper) (by positivity : 0 ≤ 4*p)
  have ht7 : t ≤ 7 := by
    by_contra! h
    nlinarith only [htSq,hpBound,h,sq_nonneg (t-8)]
  have hAmin : A ≤ A*L := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) (by omega : 0 ≤ A)
  omega

private theorem cubic_coprime {A p q X Y k : ℕ} (hA : 262 ≤ A) (hp : 5 ≤ p)
    (hk : 0 < k) (hq : 4 ≤ q) (hr : k*Y=2*p-3)
    (hAX : A*X=p*(k*Y+1)) (hAY : A*Y=q*(k*X+1)) (hcop : A.Coprime p) :
    False := by
  have hR : k*Y+1=2*(p-1) := by omega
  have hd : A ∣ p*(2*(p-1)) := ⟨X,by rw [← hR]; exact hAX.symm⟩
  obtain ⟨L,hL⟩ := hcop.dvd_mul_left.mp hd
  have hLpos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hL
    omega
  have hX : X=p*L := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < A by omega)
    rw [hAX,hR,hL]
    ring
  have hCo : A*(2*p-3)=(k*q)*(p*(k*L)+1) := by
    rw [← hr,show A*(k*Y)=k*(A*Y) by ring,hAY,hX]
    ring
  have hAZ : (262 : ℤ) ≤ A := by exact_mod_cast hA
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hqZ : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hLZ : (0 : ℤ) < L := by exact_mod_cast hLpos
  have hALZ : (A : ℤ)*L=2*((p : ℤ)-1) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hL.symm
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at h
    exact h
  have hCoZ : (A : ℤ)*(2*(p : ℤ)-3)=((k : ℤ)*q)*((p : ℤ)*((k : ℤ)*L)+1) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hCo
    push_cast [Nat.cast_sub (show 3 ≤ 2*p by omega)] at h
    exact h
  exact cubic_no_coprime hAZ hkZ hLZ hpZ hqZ hALZ hCoZ

-- Treat the least admissible denominator separately.
def H1 : Prop :=
  ∀ k q : ℕ, k%2=1 → 4 ≤ q → k*q < 260 →
    let p := (260^2-1)/(q*k^2)
    q < p → ¬ IsSquare (p*q) → ¬ Candidate 130 k p q

def H2 : Prop :=
  ∀ p q r s a b i j : ℕ, Bounds p q r s a b → Lift q s i j →
    r=2*p-3 → a+1=2*p → 1 < j →
    ¬ ((p*(r+1)).gcd (q*(s+1))).Coprime p → Lower q i j b → False

def H3 : Prop :=
  ∀ p q r s a b m l i j : ℕ, Bounds p q r s a b → Lift p r m l → Lift q s i j →
    1 < l → 1 < j → 1 < r.gcd s →
    let A := (p*(r+1)).gcd (q*(s+1))
    let k := r.gcd s
    A^2-p*q*k^2 < 2*k^2 → Lower p m l a → Lower q i j b → False

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro hfinite hCubic hDeep D k q hD hk hq hkq
  by_cases hsmall : D=130
  · subst D
    exact hfinite k q hk hq hkq
  dsimp only
  intro hqp hns hC
  let A := 2*D
  let p := (A^2-1)/(q*k^2)
  let e := A^2-p*q*k^2
  let X := p*(A+k*q)/e
  let Y := q*(A+k*p)/e
  let n := A*k*X*Y-1
  let R := ((D*X)^2-n).sqrt
  let T := ((D*Y)^2-n).sqrt
  let a := D*X-R
  let b := D*Y-T
  let g := a.gcd b
  change q < p at hqp
  change ¬ IsSquare (p*q) at hns
  change 0 < e ∧ e < 2*(q*k^2) ∧ p*(A+k*q)%e=0 ∧ q*(A+k*p)%e=0 ∧
    X.Coprime Y ∧ p ≤ k*Y ∧ 2 ≤ k*(X-Y) ∧ R^2+n=(D*X)^2 ∧ T^2+n=(D*Y)^2 ∧
    1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2 at hC
  obtain ⟨he,_,hu,hv,hXY,hpr,hgap,hR,hT,hg,hga,hab,hdiv⟩ := hC
  have hk0 : 0 < k := by omega
  have hq0 : 0 < q := by omega
  have hm : 0 < q*k^2 := by positivity
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hA2 : 1 ≤ A^2 := one_le_pow₀ hA1
  have hm' := Nat.div_add_mod (A^2-1) (q*k^2)
  change q*k^2*p+(A^2-1)%(q*k^2)=A^2-1 at hm'
  rw [show q*k^2*p=p*(q*k^2) by ring] at hm'
  have hE : e=(A^2-1)%(q*k^2)+1 := by
    dsimp only [e]
    rw [mul_assoc]
    omega
  have hEbound : e ≤ q*k^2 := by
    rw [hE]
    exact Nat.succ_le_of_lt (Nat.mod_lt _ hm)
  have hdet : e+p*(q*k^2)=A^2 := by omega
  have hu' : e*X=p*(A+k*q) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hu)
  have hv' : e*Y=q*(A+k*p) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)
  obtain ⟨hAX,hAY⟩ := recover_equations he hdet hu' hv'
  have hY : 0 < Y := by
    apply Nat.pos_of_ne_zero
    intro hy
    rw [hy,Nat.mul_zero] at hpr
    exact (not_lt_of_ge hpr) ((Nat.zero_le q).trans_lt hqp)
  have hX : 0 < X := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx,Nat.zero_sub,Nat.mul_zero] at hgap
    omega
  have hnPos : 0 < A*k*X*Y := by positivity
  have hn : n+1=A*k*X*Y := Nat.sub_add_cancel hnPos
  obtain ⟨hao,haS,haN⟩ := factor_split hR
  obtain ⟨hbo,hbS,hbN⟩ := factor_split hT
  change a ≤ D*X+R at hao
  change b ≤ D*Y+T at hbo
  change a+(D*X+R)=2*(D*X) at haS
  change b+(D*Y+T)=2*(D*Y) at hbS
  change a*(D*X+R)=n at haN
  change b*(D*Y+T)=n at hbN
  let r := k*Y
  let s := k*X
  have haSum : a+(D*X+R)=A*X := by rw [haS]; dsimp [A]; ring
  have hbSum : b+(D*Y+T)=A*Y := by rw [hbS]; dsimp [A]; ring
  have haR : a*(D*X+R)+1=r*(a+(D*X+R)) := by rw [haN,hn,haSum]; dsimp [r]; ring
  have hbR : b*(D*Y+T)+1=s*(b+(D*Y+T)) := by rw [hbN,hn,hbSum]; dsimp [s]; ring
  have hnOdd : Odd n := by
    have hEven : n+1=2*(D*k*X*Y) := by rw [hn]; dsimp [A]; ring
    exact ⟨D*k*X*Y-1,by omega⟩
  have hpa : Odd (a*(D*X+R)) := by rwa [haN]
  have hpb : Odd (b*(D*Y+T)) := by rwa [hbN]
  obtain ⟨m,l,hm0,hl0,hml,hr,hLower⟩ := lift_lower (p := p) (r := r) (by omega)
    (Nat.Odd.of_mul_left hpa) (Nat.Odd.of_mul_right hpa) hao (haSum.trans hAX) haR
  obtain ⟨i,j,hi0,hj0,hij,hs,hUpper⟩ := lift_lower (p := q) (r := s) hq
    (Nat.Odd.of_mul_left hpb) (Nat.Odd.of_mul_right hpb) hbo (hbSum.trans hAY) hbR
  have hArec : (p*(r+1)).gcd (q*(s+1))=A := by
    change (p*(k*Y+1)).gcd (q*(k*X+1))=A
    rw [← hAX,← hAY,Nat.gcd_mul_left,hXY.gcd_eq_one,mul_one]
  have hkrec : r.gcd s=k := by
    dsimp [r,s]
    rw [Nat.gcd_mul_left,hXY.symm.gcd_eq_one,mul_one]
  have hcofactors : p*r*(r+1)=q*s*(s+1) := by
    calc
      _ = r*(p*(r+1)) := by ring
      _ = n+1 := by rw [← haSum.trans hAX,← haR,haN]
      _ = s*(q*(s+1)) := by rw [← hbSum.trans hAY,← hbR,hbN]
      _ = _ := by ring
  have hAB : 262 ≤ A := by dsimp [A]; omega
  have hBounds : Bounds p q r s a b := by
    dsimp only [Bounds]
    rw [hArec,hkrec]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 0 < e ∧ e ≤ q*k^2 ∧ _ ∧ _ ∧ _
    refine ⟨hAB,⟨D,by dsimp [A]; omega⟩,hk,hq,hqp,hns,hkq,he,hEbound,hpr,?_,
      hcofactors,hg,hga,hab,hdiv⟩
    simpa [s,r,Nat.mul_sub_left_distrib] using hgap
  have hp5 : 5 ≤ p := by omega
  have hgap' : 2 ≤ s-r := by simpa [s,r,Nat.mul_sub_left_distrib] using hgap
  have hrs : r < s := by omega
  have hqDeep (hrLower : 2*p-3 ≤ r) : 1 < j := by
    by_contra! h
    have hj1 : j=1 := by omega
    have hNorm : i^2+q=1+q*i := by simpa [hj1] using hij
    have hs' : s+1=2*i := by simpa [hj1] using hs
    obtain ⟨_,hsEq⟩ := cubic_coordinates hq (by omega) hNorm hs'
    omega
  by_cases hl1 : l=1
  · have hNorm : m^2+p=1+p*m := by simpa [hl1] using hml
    have hr' : r+1=2*m := by simpa [hl1] using hr
    obtain ⟨hmEq,hrEq⟩ := cubic_coordinates (by omega) hpr hNorm hr'
    have haEq : a+1=2*p := by
      rcases hLower with ⟨_,hle⟩ | ⟨haEq,_⟩
      · have hmZ : (m : ℤ)=(p : ℤ)-1 := by
          rw [hmEq,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
        have hleZ : (m : ℤ)^2 ≤ p := by exact_mod_cast (show m^2 ≤ p by simpa [hl1] using hle)
        have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
        exfalso
        rw [hmZ] at hleZ
        nlinarith only [hleZ,hpZ,sq_nonneg ((p : ℤ)-5)]
      · simpa [hl1] using haEq
    have hCop : ¬ ((p*(r+1)).gcd (q*(s+1))).Coprime p := by
      rw [hArec]
      exact cubic_coprime hAB hp5 hk0 hq hrEq hAX hAY
    exact hCubic p q r s a b i j hBounds ⟨hi0,hj0,hij,hs⟩ hrEq haEq (hqDeep hrEq.ge) hCop hUpper
  have hl2 : 2 ≤ l := by omega
  have hAp : A < k*p := by
    have hgap'' : k*Y+1 < k*X := by
      change 2 ≤ k*X-k*Y at hgap'
      omega
    have hh := Nat.mul_lt_mul_of_pos_left hgap'' (show 0 < p by omega)
    rw [← hAX,show p*(k*X)=(k*p)*X by ring] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have hcof : e*r=(k*q)*(A+k*p) := by
    change e*(k*Y)=(k*q)*(A+k*p)
    rw [show e*(k*Y)=k*(e*Y) by ring,hv']
    ring
  have hcofZ : (e : ℤ)*r=(k*q : ℤ)*(A+(k : ℤ)*p) := by exact_mod_cast hcof
  have hk1 : 1 < k := by
    by_contra! hh
    have ht : k=1 := by omega
    have hpA : A < p := by simpa [ht] using hAp
    have hqA : q < A := by simpa [ht,A] using hkq
    have ht' : e*r=q*(A+p) := by simpa [ht] using hcof
    exact deep_one (A := A) (p := p) (q := q) (e := e) (r := r) (m := m) (l := l)
      (by exact_mod_cast hp5) (by exact_mod_cast hq) (by exact_mod_cast hqA)
      (by exact_mod_cast hpA) (by exact_mod_cast he) (by exact_mod_cast ht')
      (by exact_mod_cast hm0) (by exact_mod_cast hl2) (by exact_mod_cast hml)
      (by exact_mod_cast hr)
  have hEsZ : (e : ℤ) < 2*(k : ℤ)^2 :=
    deep_determinant (m := m) (l := l) (by exact_mod_cast hp5) (by exact_mod_cast hq0)
      (by exact_mod_cast hqp) (by exact_mod_cast hk0) (by exact_mod_cast hAp)
      hcofZ (by exact_mod_cast hm0) (by exact_mod_cast hl2) (by exact_mod_cast hml)
      (by exact_mod_cast hr)
  have hEs : e < 2*k^2 := by exact_mod_cast hEsZ
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hNormZ : (m : ℤ)^2+p*(l : ℤ)^2=1+p*(m : ℤ)*l := by exact_mod_cast hml
  obtain ⟨hlp,hmlt⟩ := norm_gap hpZ (by exact_mod_cast hm0) (by exact_mod_cast hl2) hNormZ
  have hmin := mul_le_mul (show (p : ℤ)-1 ≤ m by omega) hlp
    (show 0 ≤ (p : ℤ)-2 by omega) (show (0 : ℤ) ≤ m by positivity)
  have hrZ : (r : ℤ)+1=2*(m : ℤ)*l := by exact_mod_cast hr
  have hrLowZ : 2*(p : ℤ)-3 ≤ r := by
    nlinarith only [hrZ,hmin,hpZ,sq_nonneg ((p : ℤ)-5)]
  have hrLow : 2*p-3 ≤ r := by
    rw [← @Nat.cast_le ℤ]
    push_cast [Nat.cast_sub (show 3 ≤ 2*p by omega)]
    exact hrLowZ
  exact hDeep p q r s a b m l i j hBounds ⟨hm0,hl0,hml,hr⟩ ⟨hi0,hj0,hij,hs⟩
    (by omega) (hqDeep hrLow) (by rwa [hkrec]) (by rwa [hArec,hkrec]) hLower hUpper

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
