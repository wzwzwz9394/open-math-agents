import OMAReductions.R_arxiv_1801_04770_R2_H3_R1
import Mathlib

/-!
# A class group obstruction for two bases on one odd twist

Write α = 2 + u√(-2d), so N(α) = 2a^p. The two ideals I=(a,α)
and P=(2,α) satisfy I^p=(a^p,α), P^2=(2), P I^p=(α).
Taking a root only requires ruling out elements of order p in the class group.
For the principal case we use a divided difference with exact
2-adic order to prove uniqueness, without primitive divisor bounds.

Compare Patel, arXiv:1910.07453, Theorem 1, applied with C1=d and C2=2.
The possible exceptional bases there occupy different classes mod 8.
-/

-- Credit: @Antimony67
-- Parent: @Mob1K7105, https://github.com/lefttosolve2/open-math-agents/pull/120060

namespace OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2
open scoped nonZeroDivisors

section Ideals
open Ideal
variable {R : Type} [CommRing R]

lemma mem_first (a b : R) : a ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma mem_second (a b : R) : b ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma pair_upper (a b x : R) :
    Ideal.span {a,x} * Ideal.span {b,x} ≤ Ideal.span ({a*b,x} : Set R) := by
  rw [Ideal.mul_le]
  intro s hs t ht
  obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨m,n,rfl⟩ := Ideal.mem_span_pair.mp ht
  exact Ideal.mem_span_pair.mpr ⟨i*m,i*n*a+j*m*b+j*n*x,by ring⟩

lemma combine {J : Ideal R} {a b x : R} (hs : IsCoprime a b)
    (ha : a*x ∈ J) (hb : b*x ∈ J) : x ∈ J := by
  obtain ⟨i,j,h⟩ := hs
  have he := J.add_mem (J.mul_mem_left i ha) (J.mul_mem_left j hb)
  rwa [← mul_assoc,← mul_assoc,← add_mul,h,one_mul] at he

lemma odd_part {p : ℕ} {a x y : R} (h : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a^p) (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ p) :
    (Ideal.span ({a,x} : Set R))^j = Ideal.span {a^j,x} := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj₀ : j = 0
    · simp [hj₀]
    rw [pow_succ,ih (by omega) (by omega),pow_succ]
    refine le_antisymm (pair_upper _ _ _) ?_
    rw [Ideal.span_insert,sup_le_iff]
    let J : Ideal R := Ideal.span {a^j,x} * Ideal.span {a,x}
    have ha : a^j*a ∈ J := Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)
    have hx : x*x ∈ J := Ideal.mul_mem_mul (mem_second _ _) (mem_second _ _)
    have hxa : a*x ∈ J := by
      rw [mul_comm]
      exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hpow : a^p ∈ J := by
      obtain ⟨k,hk⟩ := pow_dvd_pow a hu
      rw [hk,pow_succ]
      exact J.mul_mem_right _ ha
    have h₄ : (4:R)*x ∈ J := by
      have hEq : (4:R)*x = x*x+2*a^p := by rw [← hn,← hs]; ring
      rw [hEq]
      exact J.add_mem hx (J.mul_mem_left 2 hpow)
    have hcop : IsCoprime a (4:R) := by
      convert (show IsCoprime a ((2:R)^2) from h.pow_right) using 1
      norm_num
    exact ⟨(Ideal.span_singleton_le_iff_mem J).mpr ha,
      (Ideal.span_singleton_le_iff_mem J).mpr (combine hcop hxa h₄)⟩


lemma above_two {a x y : R} (hc : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a) :
    (Ideal.span ({2,x} : Set R))^2 = Ideal.span {2} := by
  let P : Ideal R := Ideal.span {2,x}
  have hx : x ∈ P := mem_second _ _
  have h2 : (2:R) ∈ P := mem_first _ _
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro i hi j hj
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hi
    obtain ⟨t,u,rfl⟩ := Ideal.mem_span_pair.mp hj
    apply Ideal.mem_span_singleton.mpr
    have hx' : x*x=4*x-2*a := by rw [← hn,← hs];ring
    refine ⟨2*r*t+r*u*x+s*t*x+s*u*(2*x-a),?_⟩
    linear_combination (s*u)*hx'
  apply (Ideal.span_singleton_le_iff_mem (P*P)).mpr
  have hy : y ∈ P := by
    rw [show y=(2:R)*2-x by rw [show (2:R)*2=4 by norm_num,←hs];ring]
    exact P.sub_mem (P.mul_mem_left 2 h2) hx
  have ha : a*2 ∈ P*P := by
    rw [mul_comm a 2,← hn]
    exact Ideal.mul_mem_mul hx hy
  exact combine hc ha (Ideal.mul_mem_mul h2 h2)

lemma strand {a x y : R} (hc : IsCoprime a 2)
    (hn : x*y=2*a) :
    Ideal.span ({2,x} : Set R) * Ideal.span {a,x} = Ideal.span {x} := by
  let J : Ideal R := Ideal.span {2,x} * Ideal.span {a,x}
  refine le_antisymm ((pair_upper _ _ _).trans ?_) ?_
  · rw [(Ideal.span_pair_eq_span_right_iff_dvd).mpr (show x ∣ 2*a from ⟨y,hn.symm⟩)]
  apply (Ideal.span_singleton_le_iff_mem J).mpr
  have ha : a*x ∈ J := by
    rw [mul_comm]
    exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
  exact combine hc ha (Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _))

theorem ideal_power {p m : ℕ} {a x y : R} (hc : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a^p) (hp : p=2*m+1) :
    (Ideal.span ({2,x} : Set R) * Ideal.span {a,x})^p =
      Ideal.span {2^m*x} := by
  let P : Ideal R := Ideal.span {2,x}
  have hc' : IsCoprime (a^p) 2 := hc.pow_left
  have hw : P^p = (Ideal.span {(2:R)})^m * P := by
    calc P^p = (P^2)^m*P := by rw [hp,pow_succ,← pow_mul]
         _ = _ := by rw [show P^2 = Ideal.span {(2:R)} from above_two hc' hs hn]
  rw [mul_pow,odd_part hc hs hn p (by omega) le_rfl,hw,mul_assoc]
  rw [show P * Ideal.span {a^p,x} = Ideal.span {x} from strand hc' hn,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

/-- This step needs no Dedekind hypothesis. The p-th power identity
itself ensures that the fractional ideal is a unit. -/
theorem extract [IsDomain R] {p : ℕ} (hp : p.Prime)
    (h : ¬∃ g : ClassGroup R, orderOf g = p) (I : Ideal R)
    (a : R) (ha : a ≠ 0) (he : I^p = Ideal.span {a}) :
    ∃ b : R, Associated (b^p) a := by
  have hu : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff hp.ne_zero).mp
    rw [← FractionalIdeal.coeIdeal_pow,he]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
      (FractionRing R) ha)
  let U := hu.unit
  have hU : (U : FractionalIdeal R⁰ (FractionRing R)) = I := hu.unit_spec
  have hUp : (↑(U^p) : FractionalIdeal R⁰ (FractionRing R)) = ↑(I^p) := by
    rw [Units.val_pow_eq_pow_val,hU,FractionalIdeal.coeIdeal_pow]
  let g := ClassGroup.mk (FractionRing R) U
  have hgp : g^p=1 := by
    unfold g
    rw [← map_pow]
    exact (ClassGroup.mk_eq_one_of_coe_ideal hUp).mpr ⟨a,ha,he⟩
  have h1 : orderOf g = 1 := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hgp) with ht|ht
    · exact ht
    exact (h ⟨g,ht⟩).elim
  have hg : g = 1 := orderOf_eq_one_iff.mp h1
  obtain ⟨b,_,hb⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hU).mp hg
  rw [hb,Ideal.span_singleton_pow] at he
  exact ⟨b,Ideal.span_singleton_eq_span_singleton.mp he⟩

end Ideals


section Roots
open Zsqrtd

lemma neg_domain {D : ℤ} (hD : D < 0) : IsDomain (Zsqrtd D) := by
  have : NoZeroDivisors (Zsqrtd D) := by
    constructor
    intro x y h
    have hn := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff hD,Zsqrtd.norm_eq_zero_iff hD] at hn
    exact hn
  exact NoZeroDivisors.to_isDomain _

lemma sign_unit {D : ℤ} (hD : D ≤ -2) (u : (Zsqrtd D)ˣ) :
    (u : Zsqrtd D) = 1 ∨ (u : Zsqrtd D) = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by omega : D ≤ 0) (u : Zsqrtd D)).mpr u.isUnit
  let w : Zsqrtd D := u
  change w.re*w.re-D*w.im*w.im = 1 at h
  have h0 : w.im = 0 := by
    by_contra hne
    have h1 : 1 ≤ w.im^2 := by have := sq_pos_of_ne_zero hne;omega
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg w.im),sq_nonneg w.re]
  rw [h0] at h
  have h2 : w.re^2 = 1^2 := by linarith
  change w=1 ∨ w = -1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hr|hr
  · left;ext <;> simp [hr,h0]
  · right;ext <;> simp [hr,h0]

lemma norm_pow_int {D : ℤ} (a : Zsqrtd D) (m : ℕ) : (a^m).norm = a.norm^m :=
  map_pow (Zsqrtd.normMonoidHom (d:=D)) a m

/-- A p-th root in the order when the prime does not divide its class number. -/
theorem root_of_regular {d p m a y : ℕ}
    [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d) (hp : p.Prime) (hm : p=2*m+1)
    (hc : ¬∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g=p)
    (ha : Odd a) (hs : d*y^2+2=a^p) :
    ∃ b : Zsqrtd (-(2*(d:ℤ))),
      b^p = ((2:ℤ)^m : ℤ) * (⟨2,(y:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))) ∧
      b.norm = 2*(a:ℤ) := by
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,y⟩
  have hD : D ≤ -2 := by unfold D;omega
  have hα : α.norm = 2*(a:ℤ)^p := by
    have h : (d:ℤ)*y^2+2=(a:ℤ)^p := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def,D]
    linarith only [h]
  have hco : IsCoprime (a : Zsqrtd D) 2 := by
    have h := (ha.coprime_two_right.isCoprime).map (Int.castRingHom (Zsqrtd D))
    simpa using h
  have hs' : α + star α = 4 := by
    ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Zsqrtd D)^p := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hpow := ideal_power hco hs' hn hm
  let z : Zsqrtd D := 2^m*α
  have hzn : z.norm = (2*(a:ℤ))^p := by
    have h2 : (2:Zsqrtd D).norm=4 := by norm_num [Zsqrtd.norm_def]
    rw [show z=2^m*α from rfl,Zsqrtd.norm_mul,norm_pow_int,h2,hα,mul_pow]
    rw [show (4:ℤ)=2^2 by norm_num,← pow_mul,hm,pow_succ (2:ℤ)]
    ring
  have hznz : z ≠ 0 := by
    intro hz
    rw [hz,Zsqrtd.norm_zero] at hzn
    have ha0 := ha.pos
    exact (show (0:ℤ) < (2*(a:ℤ))^p by positivity).ne hzn
  obtain ⟨b,u,hu⟩ := extract hp hc _ z hznz hpow
  have ho : Odd p := ⟨m,hm⟩
  have hn' : b.norm=2*(a:ℤ) := by
    apply (show Odd p from ho).pow_injective
    change b.norm^p = (2*(a:ℤ))^p
    rw [← norm_pow_int,← hzn]
    exact Zsqrtd.norm_eq_of_associated (by omega : D ≤ 0) ⟨u,hu⟩
  have he : ∃ v : Zsqrtd D, v^p=z ∧ v.norm=2*(a:ℤ) := by
    rcases sign_unit hD u with h|h
    · rw [h,mul_one] at hu
      exact ⟨b,hu,hn'⟩
    · rw [h,mul_neg_one] at hu
      exact ⟨-b,by rw [ho.neg_pow,hu],by rw [Zsqrtd.norm_neg,hn']⟩
  obtain ⟨v,hv,hv'⟩ := he
  refine ⟨v,?_,hv'⟩
  change v^p = (((2:ℤ)^m:ℤ):Zsqrtd D)*α
  push_cast
  exact hv

end Roots


section Normalize
open Zsqrtd

lemma im_dvd_pow {D : ℤ} (v : Zsqrtd D) {t : ℤ} (ht : t ∣ v.im) (n : ℕ) :
    t ∣ (v^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_left ih _)

/-- The real part of a root must be ±2. After dividing its square by
two, all imaginary parts of the new powers retain the needed factor. -/
lemma root_real {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) : b.re=2 ∨ b.re= -2 := by
  let D := -(2*(d:ℤ))
  have h2 : (2:ℤ) ∣ b.re := by
    have hh : (2:ℤ) ∣ b.re^2 := by
      refine ⟨(a:ℤ)-d*b.im*b.im,?_⟩
      rw [Zsqrtd.norm_def] at hn
      linarith only [hn]
    exact (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hh
  obtain ⟨t,ht⟩ := h2
  let γ : Zsqrtd D := ⟨2*t^2-(d:ℤ)*b.im^2,2*t*b.im⟩
  let z : Zsqrtd D := ⟨2,(y:ℤ)⟩
  have hγ : b^2 = (2:Zsqrtd D)*γ := by
    ext <;> simp [sq,ht,γ,D] <;> ring
  have he : γ^m*b = z := by
    apply mul_left_cancel₀ (show (2:Zsqrtd D)^m ≠ 0 by
      apply pow_ne_zero
      intro h
      have hh := congrArg Zsqrtd.re h
      norm_num at hh)
    rw [pow_succ,pow_mul,hγ,mul_pow,Int.cast_pow] at hb
    rw [← mul_assoc]
    simpa only [Int.cast_ofNat] using hb
  have hd : t ∣ γ.im := dvd_mul_of_dvd_left (dvd_mul_left t 2) _
  obtain ⟨q,hq⟩ := im_dvd_pow γ hd m
  have hh := congrArg Zsqrtd.re he
  rw [Zsqrtd.re_mul,ht,hq] at hh
  have hu : t ∣ 1 := by
    refine ⟨(γ^m).re-(d:ℤ)*q*b.im,?_⟩
    change _ = (2:ℤ) at hh
    dsimp only [D] at hh
    linarith only [hh]
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hu) with ht'|ht' <;> omega

end Normalize


section Divide
open Finset

lemma odd_step {x y : ℤ} (hx : Odd x) (hy : Odd y) (n : ℕ) :
    ∃ u : ℤ, Odd u ∧ x^(2*n+1)-y^(2*n+1)=(x-y)*u := by
  induction n with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨x^2*u + (x+y)*y^(2*n+1),
      (hx.pow.mul hu).add_even ((hx.add_odd hy).mul_right _),?_⟩
    rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add,pow_add]
    linear_combination x^2*he

lemma exact_order {x y : ℤ} (hx : Odd x) (hy : Odd y) (hd : 4 ∣ x-y)
    {a : ℕ} (ha : Odd a) (t : ℕ) :
    ∃ u : ℤ, Odd u ∧ x^(2^t*a)-y^(2^t*a)=(x-y)*2^t*u := by
  induction t with
  | zero =>
    obtain ⟨n,rfl⟩ := ha
    simpa using odd_step hx hy n
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    let k := 2^t*a
    obtain ⟨b,hb⟩ := dvd_trans hd (sub_dvd_pow_sub_pow x y k)
    have hs : x^k+y^k = 2*(2*b+y^k) := by linarith only [hb]
    have ho : Odd (2*b+y^k) := (even_two.mul_right b).add_odd hy.pow
    refine ⟨u*(2*b+y^k),hu.mul ho,?_⟩
    have hk : 2^(t+1)*a=k*2 := by unfold k;ring
    rw [hk,pow_mul x k 2,pow_mul y k 2,sq_sub_sq,hs]
    change x^k-y^k=_ at he
    rw [he]
    ring

lemma choose_identity {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    (2*m+1).choose (2*j+1)*(2*j+1)*j =
      (2*m+1)*m*((2*m-1).choose (2*j-1)) := by
  have h := Nat.add_one_mul_choose_eq (2*m-1) (2*j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m),Nat.sub_add_cancel (by omega : 1 ≤ 2*j)] at h
  rw [← Nat.add_one_mul_choose_eq]
  nlinarith only [congrArg (fun n => (2*m+1)*n) h]

/-- Every coefficient except the leading one has at least one
additional factor of two compared with the index m. -/
lemma coefficient {m t j : ℕ} (hm : 0 < m) (ht : 2^t ∣ m) (hj : 0 < j) :
    2^(t+1) ∣ (2*m+1).choose (2*j+1)*2^j := by
  let c := (2*m+1).choose (2*j+1)
  have h : 2^t ∣ c*(2*j+1)*j := by
    unfold c
    rw [choose_identity hm hj]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _
  obtain ⟨r,b,hb,hj'⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hd : 2^t ∣ c*2^r*((2*j+1)*b) := by
    rw [show c*2^r*((2*j+1)*b)=c*(2*j+1)*j by
      calc _ = c*(2*j+1)*(2^r*b) := by ring
           _ = _ := by rw [← hj']]
    exact h
  have hodd : Odd ((2*j+1)*b) := (odd_two_mul_add_one j).mul hb
  have hc : 2^t ∣ c*2^r := (hodd.coprime_two_left.pow_left t).dvd_of_dvd_mul_right hd
  have hr : r+1 ≤ j := r.lt_two_pow_self.trans_le (Nat.le_of_dvd hj ⟨b,hj'⟩)
  rw [pow_succ]
  apply dvd_trans (mul_dvd_mul_right hc 2)
  rw [mul_assoc,← pow_succ]
  exact mul_dvd_mul (dvd_refl c) (pow_dvd_pow 2 hr)


/-- Exact order of the difference. In applications x and y are
the negatives of d times squares of odd integers. -/
theorem difference {m : ℕ} (hm : 0 < m) {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (hd : 4 ∣ x-y) :
    let F := fun z : ℤ => ∑ j ∈ range (m+1),
      ((2*m+1).choose (2*j+1):ℤ) * 2^j * z^(m-j)
    ∃ t : ℕ, ∃ z : ℤ, Odd z ∧ F x-F y = (x-y)*2^t*z := by
  let a := fun j : ℕ => ((2*m+1).choose (2*j+1):ℤ)*2^j
  let f := fun j : ℕ => a j*x^(m-j)-a j*y^(m-j)
  obtain ⟨t,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ht : 2^t ∣ m := ⟨b,he⟩
  obtain ⟨u,hu,hxy⟩ := exact_order hx hy hd hb t
  rw [← he] at hxy
  have hdv : (x-y)*(2:ℤ)^(t+1) ∣ ∑ j ∈ (range (m+1)).erase 0, f j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := Nat.pos_of_ne_zero (mem_erase.mp hj).1
    have hc : (2:ℤ)^(t+1) ∣ a j := by
      unfold a
      exact_mod_cast coefficient hm ht hj'
    unfold f
    rw [← mul_sub,mul_comm (a j)]
    exact mul_dvd_mul (sub_dvd_pow_sub_pow x y _) hc
  obtain ⟨v,hv⟩ := hdv
  have hfirst : f 0 = (2*(m:ℤ)+1)*((x-y)*2^t*u) := by
    simp only [f,a,Nat.mul_zero,Nat.zero_add,Nat.choose_one_right,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_zero,mul_one,Nat.sub_zero]
    rw [← mul_sub,hxy]
  have ho : Odd (2*(m:ℤ)+1) := ⟨m,rfl⟩
  refine ⟨t,(2*(m:ℤ)+1)*u+2*v,(ho.mul hu).add_even (even_two.mul_right v),?_⟩
  dsimp only
  rw [← sum_sub_distrib]
  change ∑ j ∈ range (m+1), f j = _
  rw [← add_sum_erase _ f (show 0 ∈ range (m+1) by simp),hfirst,hv]
  ring

theorem unique_sign {m : ℕ} (hm : 0 < m) {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (hd : 4 ∣ x-y)
    (h : let F := fun z : ℤ => ∑ j ∈ range (m+1),
       ((2*m+1).choose (2*j+1):ℤ)*2^j*z^(m-j)
     (F x=1 ∨ F x= -1) ∧ (F y=1 ∨ F y= -1)) : x=y := by
  let F := fun z : ℤ => ∑ j ∈ range (m+1),
       ((2*m+1).choose (2*j+1):ℤ)*2^j*z^(m-j)
  change (F x=1 ∨ F x= -1) ∧ (F y=1 ∨ F y= -1) at h
  obtain ⟨t,z,hz,he⟩ := difference hm hx hy hd
  change F x-F y = (x-y)*2^t*z at he
  have hf : 4 ∣ F x-F y := he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have h0 : (x-y)*((2:ℤ)^t*z) = 0 := by rw [← mul_assoc,← he];omega
  have hn : z ≠ 0 := by rw [Int.odd_iff] at hz;omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
    (mul_ne_zero (pow_ne_zero t (by decide)) hn))

end Divide


section Expansion
open Finset Zsqrtd

lemma re_range {D : ℤ} (n : ℕ) (f : ℕ → Zsqrtd D) :
    (∑ j ∈ range n, f j).re = ∑ j ∈ range n, (f j).re := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,Zsqrtd.re_add,ih]

lemma just_odd (f : ℕ → ℤ) (m : ℕ) (hz : ∀ i ≤ m, f (2*i)=0) :
    (∑ i ∈ range (2*m+1+1), f i) = ∑ j ∈ range (m+1), f (2*j+1) := by
  induction m with
  | zero =>
    rw [sum_range_succ,sum_range_succ,hz 0 (by omega)]
    simp
  | succ m ih =>
    rw [show 2*(m+1)+1+1=2*m+1+1+1+1 by omega,sum_range_succ,
      sum_range_succ,ih (fun i hi => hz i (by omega)),sum_range_succ (fun j => f (2*j+1)) (m+1)]
    rw [show 2*m+1+1=2*(m+1) by omega,hz (m+1) le_rfl,add_zero]
    rw [show 2*(m+1)+1=2*m+3 by omega]

lemma imaginary_square {D : ℤ} (s : ℤ) (k : ℕ) :
    (⟨0,s⟩ : Zsqrtd D)^(2*k) = (((D*s^2)^k : ℤ) : Zsqrtd D) := by
  have h : (⟨0,s⟩ : Zsqrtd D)^2 = ((D*s^2:ℤ) : Zsqrtd D) := by
    ext <;> simp [sq] <;> ring
  rw [pow_mul,h,Int.cast_pow]

lemma expansion (d : ℕ) (s : ℤ) (m : ℕ) :
    ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re =
      (2:ℤ)^(m+1) * ∑ j ∈ range (m+1),
        ((2*m+1).choose (2*j+1):ℤ) * 2^j * (-(d:ℤ)*s^2)^(m-j) := by
  let D := -(2*(d:ℤ))
  let w : Zsqrtd D := ⟨0,s⟩
  let g := fun k : ℕ => (((2:ℤ):Zsqrtd D)^k * w^(2*m+1-k) *
    ((2*m+1).choose k:ℕ)).re
  have hz (i : ℕ) (hi : i ≤ m) : g (2*i) = 0 := by
    dsimp only [g,w]
    rw [show 2*m+1-2*i=2*(m-i)+1 by omega,pow_succ (⟨0,s⟩ : Zsqrtd D),
      imaginary_square,← Int.cast_pow]
    simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast]
    ring
  have first : (⟨2,s⟩ : Zsqrtd D) = ((2:ℤ):Zsqrtd D)+w := by ext <;> simp [w]
  change ((⟨2,s⟩ : Zsqrtd D)^(2*m+1)).re = _
  rw [first,add_pow,re_range]
  change ∑ i ∈ range (2*m+1+1), g i = _
  rw [just_odd g m hz,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  dsimp only [g,w]
  rw [show 2*m+1-(2*j+1)=2*(m-j) by omega,imaginary_square,← Int.cast_pow]
  simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast,
    zero_mul,mul_zero,add_zero]
  rw [show D*s^2=2*(-(d:ℤ)*s^2) by unfold D;ring,mul_pow]
  have h : (2:ℤ)^(2*j+1)*2^(m-j) = 2^(m+1)*2^j := by
    rw [← pow_add,← pow_add,show 2*j+1+(m-j)=m+1+j by omega]
  rw [← mul_assoc,h]
  ring

lemma normalized_sign {d m a y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) :
    let F := ∑ j ∈ range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  have hr := root_real b hb hn
  have he : ∃ s : ℤ, (2:ℤ)-a = -(d:ℤ)*s^2 ∧
      (((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = 2^(m+1) ∨
       ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = -(2^(m+1))) := by
    have h := congrArg Zsqrtd.re hb
    rw [Zsqrtd.re_smul] at h
    change (b^(2*m+1)).re = (2:ℤ)^m*2 at h
    rw [← pow_succ] at h
    rw [Zsqrtd.norm_def] at hn
    rcases hr with hr|hr
    · refine ⟨b.im,?_,Or.inl ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,b.im⟩ : Zsqrtd (-(2*(d:ℤ))))=b by ext <;> simp [hr],h]
    · refine ⟨-b.im,?_,Or.inr ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,-b.im⟩ : Zsqrtd (-(2*(d:ℤ))))= -b by ext <;> simp [hr],
          (odd_two_mul_add_one m).neg_pow,re_neg,h]
  obtain ⟨s,hs,he⟩ := he
  rw [expansion] at he
  dsimp only
  rw [hs]
  rcases he with he|he
  · left
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_one]
    exact he
  · right
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_neg_one]
    exact he

end Expansion


section Obstruction

/-- If both twisted powers admit element roots, their odd inputs
are in the same residue class modulo four and the roots give equal bases. -/
lemma principal_unique {d p m a b u v : ℕ}
    [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hm : p = 2*m+1) (hp : 1 < p)
    (hd : Odd d) (ha : a%8 = (d+2)%8) (hb : b%8 = (d+2)%8)
    (h₁ : ∃ x : Zsqrtd (-(2*(d:ℤ))),
      x^p = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(u:ℤ)⟩ ∧ x.norm=2*(a:ℤ))
    (h₂ : ∃ x : Zsqrtd (-(2*(d:ℤ))),
      x^p = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(v:ℤ)⟩ ∧ x.norm=2*(b:ℤ)) :
    a=b := by
  obtain ⟨x,hx,hx'⟩ := h₁
  obtain ⟨y,hy,hy'⟩ := h₂
  rw [hm] at hx hy
  have ha' := normalized_sign x hx hx'
  have hb' := normalized_sign y hy hy'
  have ho := Nat.odd_iff.mp hd
  have hx₀ : Odd (2-(a:ℤ)) := Int.odd_iff.mpr (by omega)
  have hy₀ : Odd (2-(b:ℤ)) := Int.odd_iff.mpr (by omega)
  have hgap : (4:ℤ) ∣ (2-(a:ℤ))-(2-(b:ℤ)) := by omega
  have := unique_sign (by omega : 0 < m) hx₀ hy₀ hgap ⟨ha',hb'⟩
  omega

/-- Uniform obstruction. The conclusion uses the ideal class group of
Z[√(-2d)] itself. No finiteness or class enumeration lemma is assumed. -/
theorem torsion_obstruction {d p a b u v : ℕ}
    [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : Odd d) (hp : p.Prime) (hop : Odd p)
    (ha : a%8 = (d+2)%8) (hb : b%8 = (d+2)%8)
    (hu : d*u^2+2=a^p) (hv : d*v^2+2=b^p)
    (hab : a ≠ b) :
    ∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g=p := by
  by_contra hc
  obtain ⟨m,hm⟩ := hop
  have ho := Nat.odd_iff.mp hd
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have hbo : Odd b := Nat.odd_iff.mpr (by omega)
  exact hab (principal_unique hm hp.one_lt hd ha hb
    (root_of_regular hd.pos hp hm hc hao hu)
    (root_of_regular hd.pos hp hm hc hbo hv))

theorem class_divisor {d p a b u v : ℕ}
    [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : Odd d) (hp : p.Prime) (hop : Odd p)
    (ha : a%8 = (d+2)%8) (hb : b%8 = (d+2)%8)
    (hu : d*u^2+2=a^p) (hv : d*v^2+2=b^p)
    (hab : a ≠ b) :
    p ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) := by
  obtain ⟨g,hg⟩ := torsion_obstruction hd hp hop ha hb hu hv hab
  exact hg ▸ orderOf_dvd_natCard g

end Obstruction



/-- Finite class table. Count reduced forms of discriminant -8d. -/
def H1 : Prop :=
  ∀ (d p : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))], Squarefree d → Odd d →
    d ≤ 300 → p.Prime → 7 ≤ p →
    p ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) →
    ((p=7 ∧ (d=67 ∨ d=139 ∨ d=187 ∨ d=227 ∨ d=247 ∨ d=251 ∨ d=253 ∨ d=265)) ∨
      (p=11 ∧ (d=163 ∨ d=277)) ∨ (p=13 ∧ (d=157 ∨ d=229)))

/-- The exceptional twists. A single point suffices to test each
of the twelve cases. There is no upper bound on a. -/
def H2 : Prop :=
  ∀ d p a u : ℕ, ((p=7 ∧ (d=67 ∨ d=139 ∨ d=187 ∨ d=227 ∨ d=247 ∨ d=251 ∨ d=253 ∨ d=265)) ∨
      (p=11 ∧ (d=163 ∨ d=277)) ∨ (p=13 ∧ (d=157 ∨ d=229))) →
    2 < a → Odd u → a%8=(d+2)%8 → a.Coprime (d*u) → d*u^2+2 ≠ a^p

/-- Larger twists with genuine p-torsion. -/
def H3 : Prop :=
  ∀ (d p a b u v : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))],
    300 < d → Squarefree d → Odd d → p.Prime → 7 ≤ p →
    (∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g=p) →
    2 < a → 2 < b → a ≠ b → Odd u → Odd v →
    a%8=(d+2)%8 → b%8=(d+2)%8 →
    a.Coprime (d*u) → b.Coprime (d*v) →
    d*u^2+2=a^p → d*v^2+2=b^p → False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2_H3_R1.H1 := by
  intro h₁ h₂ h₃ d p a b u v hsf hd hp hp7 ha hb hu hv hma hmb hca hcb hea heb
  haveI : IsDomain (Zsqrtd (-(2*(d:ℤ)))) := neg_domain (by have := hd.pos; omega)
  have ho := hp.odd_of_ne_two (by omega)
  by_contra hab
  rcases le_or_gt d 300 with h|h
  · have hc := class_divisor hd hp ho hma hmb hea heb hab
    have ht := h₁ d p hsf hd h hp hp7 hc
    exact h₂ d p a u ht ha hu hma hca hea
  · have ht := torsion_obstruction hd hp ho hma hmb hea heb hab
    exact h₃ d p a b u v h hsf hd hp hp7 ht ha hb hab hu hv hma hmb hca hcb hea heb


end OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2
