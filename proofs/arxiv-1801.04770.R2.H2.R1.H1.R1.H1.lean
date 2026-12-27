import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H1_R1
import Mathlib

/-!
# Small odd squarefree twists at the three composite exponents

We first show that one point would force an ideal of order 2e.
Gauss reduction and finite principal-power certificates then
bound the possibilities independently of the base.

-/

-- Credit: @Antimony67
-- Parent branch by @walterreade, https://lefttosolve.com/r/147694
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195

namespace OMA.SmallOddOrders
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

variable [IsDomain R]

lemma principal_cancel {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I*J = Ideal.span {x}) (hi : ∃ a, I = Ideal.span {a}) :
    ∃ b, J = Ideal.span {b} := by
  obtain ⟨a,rfl⟩ := hi
  have hm : x ∈ Ideal.span {a} * J := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp hm
  have ha : a ≠ 0 := fun e => hx (by rw [← hb,e,zero_mul])
  refine ⟨b,(Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hb]

lemma double_strand {P I : Ideal R} {x : R} {e : ℕ} (hx : x ≠ 0)
    (h2 : (2:R) ≠ 0) (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x}) :
    ∃ z : R, z ≠ 0 ∧ I^(2*e) = Ideal.span {z} := by
  have hh : Ideal.span {2} * I^(2*e) = Ideal.span {x^2} := by
    rw [← hP,Nat.mul_comm 2 e,pow_mul,← mul_pow,h,Ideal.span_singleton_pow]
  have hm : x^2 ∈ Ideal.span {2} * I^(2*e) := by
    rw [hh]; exact Ideal.subset_span (by simp)
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  refine ⟨z,fun e => (pow_ne_zero 2 hx) (by rw [← hz,e,mul_zero]),
    (Ideal.span_singleton_mul_right_inj h2).mp ?_⟩
  rw [hh,Ideal.span_singleton_mul_span_singleton,hz]

/-- The nonzero principal power supplies invertibility. -/
theorem order_witness {I : Ideal R} {n : ℕ} (hn : n ≠ 0)
    (hz : ∃ z : R, z ≠ 0 ∧ I^n = Ideal.span {z}) :
    ∃ g : ClassGroup R, orderOf g ∣ n ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
  obtain ⟨z,hz,he⟩ := hz
  have hu : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff hn).mp
    rw [← FractionalIdeal.coeIdeal_pow,he]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
      (FractionRing R) hz)
  let U := hu.unit
  have hU : (U : FractionalIdeal R⁰ (FractionRing R)) = I := hu.unit_spec
  let g := ClassGroup.mk (FractionRing R) U
  have h (k : ℕ) : orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
    have hk : (↑(U^k) : FractionalIdeal R⁰ (FractionRing R)) = ↑(I^k) := by
      rw [Units.val_pow_eq_pow_val,hU,FractionalIdeal.coeIdeal_pow]
    unfold g
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow]
    exact ClassGroup.mk_eq_one_of_coe_ideal hk
  exact ⟨g,(h n).mpr ⟨z,hz,he⟩,h⟩

/-- A principal power at exponent 2k with e=k(2m+1) makes
P I^k principal. This supplies an element root up to association. -/
lemma principal_descent {P I : Ideal R} {x : R} {k m e : ℕ} (hx : x ≠ 0)
    (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x})
    (he : e=k*(2*m+1)) (hi : ∃ y, I^(2*k) = Ideal.span {y}) :
    ∃ b : R, Associated (b^(2*m+1)) (2^m*x) := by
  have ht : (I^(2*k))^m * (P*I^k) = Ideal.span {x} := by
    rw [← pow_mul,← h,he,show k*(2*m+1)=2*k*m+k by ring,pow_add]
    exact mul_left_comm _ _ _
  have hm : ∃ y, (I^(2*k))^m = Ideal.span {y} := by
    obtain ⟨y,hy⟩ := hi
    exact ⟨y^m,by rw [hy,Ideal.span_singleton_pow]⟩
  obtain ⟨b,hb⟩ := principal_cancel hx ht hm
  refine ⟨b,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow,← hb,mul_pow,← pow_mul,← he,pow_succ,
    pow_mul,hP,mul_assoc,h,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

end Ideals

section Euclidean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a230596.R1.H2.R1.lean#L115-L178 (via LTS Wiki)
lemma normPositive {y : (Zsqrtd (-2))} (hy : y ≠ 0) : 0 < y.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) y) (Ne.symm (fun h => hy ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)))

lemma bmodSquare (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4*a.bmod m*a.bmod m ≤ (m:ℤ)*m := by
  have h1 := Int.le_bmod (x:=a) hm
  have h2 := Int.bmod_lt (x:=a) hm
  have hx : 0 ≤ (m:ℤ) + 2*a.bmod m := by omega
  have hy : 0 ≤ (m:ℤ) - 2*a.bmod m := by omega
  nlinarith [mul_nonneg hx hy]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a230596.R1.H2.R1.lean#L127-L157 (via LTS Wiki)
lemma hasEuclideanQuotient (x y : (Zsqrtd (-2))) (hy : y ≠ 0) :
    ∃ q : (Zsqrtd (-2)), (x-y*q).norm < y.norm := by
  let roundedQuotient (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) :=
    let a := x * star y
    let m := y.norm.natAbs
    ⟨a.re.bdiv m, a.im.bdiv m⟩
  refine ⟨roundedQuotient x y, ?_⟩
  let a := x*star y
  let m := y.norm.natAbs
  have hpos := normPositive hy
  have hcast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg hpos.le
  have hm : 0 < m := by omega
  have hprod : (x-y*roundedQuotient x y)*star y =
      (⟨a.re.bmod m,a.im.bmod m⟩ : (Zsqrtd (-2))) := by
    calc
      _ = a - (y.norm:(Zsqrtd (-2)))*roundedQuotient x y := by dsimp [a]; rw [Zsqrtd.norm_eq_mul_conj]; ring
      _ = _ := by
        ext
        · change a.re-(y.norm*(a.re.bdiv m)+(-2)*0*(a.im.bdiv m)) = a.re.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
        · change a.im-(y.norm*(a.im.bdiv m)+0*(a.re.bdiv m)) = a.im.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
  have hn := congrArg Zsqrtd.norm hprod
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at hn
  change _ = a.re.bmod m*a.re.bmod m-(-2)*a.im.bmod m*a.im.bmod m at hn
  have h1 := bmodSquare a.re m hm
  have h2 := bmodSquare a.im m hm
  rw [hcast] at h1 h2
  have hlt : (x-y*roundedQuotient x y).norm*y.norm < y.norm*y.norm := by
    nlinarith [mul_pos hpos hpos]
  exact (mul_lt_mul_iff_left₀ hpos).mp hlt

-- Source: adapted from the EuclideanDomain construction in irreduciblePrime in the same file.
lemma principal_two (I : Ideal (Zsqrtd (-2))) :
    ∃ b : Zsqrtd (-2), I = Ideal.span {b} := by
  classical
  let quo (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) := if hy : y = 0 then 0 else Classical.choose (hasEuclideanQuotient x y hy)
  let _ : EuclideanDomain (Zsqrtd (-2)) := {
    (inferInstance : CommRing (Zsqrtd (-2))), (inferInstance : Nontrivial (Zsqrtd (-2))) with
    quotient := quo
    remainder := fun x y => x-y*quo x y
    quotient_zero := fun x => by simp [quo]
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := fun x y hy => by
      have h : (x-y*quo x y).norm < y.norm := by simpa [quo,hy] using Classical.choose_spec (hasEuclideanQuotient x y hy)
      have h1 := Zsqrtd.norm_nonneg (by decide) (x-y*quo x y)
      have h2 := Zsqrtd.norm_nonneg (by decide) y
      omega
    mul_left_not_lt := fun x y hy => by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hp : 0<y.norm.natAbs := by have := normPositive hy; omega
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hp) }
  exact ⟨_,(Ideal.span_singleton_generator I).symm⟩

end Euclidean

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
    ext <;> simp [sq]
    ring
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


section Order
open Zsqrtd

lemma associated_sign {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d)
    (hα : (⟨2,(y:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^(2*m+1))
    (hex : ∃ b : Zsqrtd (-(2*(d:ℤ))), Associated (b^(2*m+1)) (2^m*⟨2,(y:ℤ)⟩)) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  let p := 2*m+1
  have hm : p=2*m+1 := rfl
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,y⟩
  have hD : D ≤ -2 := by unfold D;omega
  change α.norm=2*(a:ℤ)^p at hα
  let z : Zsqrtd D := 2^m*α
  have hzn : z.norm = (2*(a:ℤ))^p := by
    have h2 : (2:Zsqrtd D).norm=4 := by norm_num [Zsqrtd.norm_def]
    rw [show z=2^m*α from rfl,Zsqrtd.norm_mul,norm_pow_int,h2,hα,mul_pow]
    rw [show (4:ℤ)=2^2 by norm_num,← pow_mul,hm,pow_succ (2:ℤ)]
    ring
  change ∃ b : Zsqrtd D, Associated (b^p) z at hex
  obtain ⟨b,u,hu⟩ := hex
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
  refine normalized_sign (y:=y) v ?_ hv'
  change v^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd D)*α
  push_cast
  exact hv

/-- Neither a cube nor a fifth power can collapse at a large input. -/
lemma small_trace {a m : ℕ} (ha : 27 ≤ a) (hm : m=1 ∨ m=2) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    ¬ (F=1 ∨ F= -1) := by
  have h : (27:ℤ) ≤ a := by exact_mod_cast ha
  dsimp only
  intro hF
  rcases hm with rfl|rfl
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    omega
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    rcases hF with hf|hf <;> nlinarith [sq_nonneg ((a:ℤ)-27)]

lemma two_nonprincipal {d : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 1 < d) {P : Ideal (Zsqrtd (-(2*(d:ℤ))))}
    (hP : P^2 = Ideal.span {2}) :
    ¬ ∃ b, P = Ideal.span {b} := by
  rintro ⟨b,hb⟩
  rw [hb,Ideal.span_singleton_pow] at hP
  have h := Zsqrtd.norm_eq_of_associated (by omega : -(2*(d:ℤ)) ≤ 0)
    (Ideal.span_singleton_eq_span_singleton.mp hP)
  have h2 : (2:Zsqrtd (-(2*(d:ℤ)))).norm=4 := by norm_num [Zsqrtd.norm_def]
  rw [norm_pow_int,h2] at h
  have h' : b.norm^2 = 2^2 := by linarith
  have hn : b.norm = 2 := by
    have := Zsqrtd.norm_nonneg (by omega : -(2*(d:ℤ)) ≤ 0) b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h|h <;> omega
  rw [Zsqrtd.norm_def] at hn
  by_cases hi : b.im = 0
  · rw [hi] at hn
    have hr : b.re ≤ -2 ∨ b.re = -1 ∨ b.re = 0 ∨ b.re = 1 ∨ 2 ≤ b.re := by omega
    rcases hr with h|h|h|h|h <;> nlinarith
  have hx : 1 ≤ b.im^2 := by have := sq_pos_of_ne_zero hi;omega
  have hy : 2 ≤ (d:ℤ) := by omega
  nlinarith only [hn,sq_nonneg b.re,mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℤ) by omega),hy]

lemma no_loss {d a e u k m : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    {P I : Ideal (Zsqrtd (-(2*(d:ℤ))))} (hd : 0 < d) (ha : 2 < a)
    (hP : P^2 = Ideal.span {2})
    (hs : P*I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (hα : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^e)
    (hk : 3 ≤ k) (hm : m=1 ∨ m=2) (he : e=k*(2*m+1)) :
    ¬ ∃ y, I^(2*k) = Ideal.span {y} := by
  intro hi
  have hx : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    norm_num at this
  have hh := principal_descent hx hP hs he hi
  have hn : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*((a^k:ℕ):ℤ)^(2*m+1) := by
    rw [hα,he,pow_mul, Nat.cast_pow]
  have hbound : 27 ≤ a^k := by
    calc 27 = (3:ℕ)^3 := by norm_num
         _ ≤ a^3 := Nat.pow_le_pow_left ha _
         _ ≤ a^k := Nat.pow_le_pow_right (by omega) hk
  exact small_trace hbound hm (associated_sign hd hn hh)

/-- List the possible drops in order by a prime factor, using
only arithmetic bounded by 50. -/
lemma drop_order {o e : ℕ} (he : e=9 ∨ e=15 ∨ e=25) (ho : o ∣ 2*e) (hne : o ≠ 2*e) :
    o ∣ e ∨ ∃ k m : ℕ, 3 ≤ k ∧ (m=1 ∨ m=2) ∧ e=k*(2*m+1) ∧ o ∣ 2*k := by
  have hl : o ≤ 2*e := Nat.le_of_dvd (by omega) ho
  have h : ∀ n : Fin 51,
      (↑n ∣ (18:ℕ) → n.val ≠ 18 → n.val ∣ 9 ∨ n.val ∣ 6) ∧
      (↑n ∣ (30:ℕ) → n.val ≠ 30 → n.val ∣ 15 ∨ n.val ∣ 6 ∨ n.val ∣ 10) ∧
      (↑n ∣ (50:ℕ) → n.val ≠ 50 → n.val ∣ 25 ∨ n.val ∣ 10) := by decide +kernel
  obtain ⟨h₉,h₁₅,h₂₅⟩ := h ⟨o,by omega⟩
  rcases he with rfl|rfl|rfl
  · rcases h₉ ho hne with h|h
    · exact .inl h
    exact .inr ⟨3,1,le_rfl,.inl rfl,rfl,h⟩
  · rcases h₁₅ ho hne with h|h|h
    · exact .inl h
    · exact .inr ⟨3,2,le_rfl,.inr rfl,rfl,h⟩
    exact .inr ⟨5,1,by decide,.inl rfl,rfl,h⟩
  · rcases h₂₅ ho hne with h|h
    · exact .inl h
    exact .inr ⟨5,2,by decide,.inr rfl,rfl,h⟩

/-- A single point forces an element of order 2e. The certificate
identifies it by its principal powers for future use. -/
theorem full_order {d a e u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d) (ha : 2 < a) (ho : Odd a)
    (he : e=9 ∨ e=15 ∨ e=25) (hs : d*u^2+2=a^e) :
    1 < d ∧ ∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g = 2*e ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : Zsqrtd (-(2*(d:ℤ))), b ≠ 0 ∧
        (Ideal.span {(a:Zsqrtd (-(2*(d:ℤ)))),⟨2,(u:ℤ)⟩})^k = Ideal.span {b} := by
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,u⟩
  let I : Ideal (Zsqrtd D) := Ideal.span {(a:Zsqrtd D),α}
  let P : Ideal (Zsqrtd D) := Ideal.span {2,α}
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def,D]
    linarith only [h]
  have hco : IsCoprime (a : Zsqrtd D) 2 := by
    have h := (ho.coprime_two_right.isCoprime).map (Int.castRingHom (Zsqrtd D))
    simpa using h
  have hs' : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Zsqrtd D)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hP : P^2 = Ideal.span {2} := above_two hco.pow_left hs' hn
  have hI : P*I^e = Ideal.span {α} := by
    unfold I
    rw [odd_part hco hs' hn e (by omega) le_rfl]
    exact strand hco.pow_left hn
  have hx : α ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num [α] at this
  have h₂ : (2:Zsqrtd D) ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num at this
  have hd' : 1 < d := by
    by_contra! hh
    have heq : d = 1 := by omega
    have hj (k : ℕ) : ∃ b, I^(2*k) = Ideal.span {b} := by
      have hp : ∀ J : Ideal (Zsqrtd (-(2*(d:ℤ)))), ∃ b, J = Ideal.span {b} := by
        rw [heq]
        exact principal_two
      exact hp _
    rcases he with h|h|h
    · exact no_loss hd ha hP hI hα (k:=3) (m:=1) le_rfl (.inl rfl) h (hj 3)
    · exact no_loss hd ha hP hI hα (k:=3) (m:=2) le_rfl (.inr rfl) h (hj 3)
    · exact no_loss hd ha hP hI hα (k:=5) (m:=2) (by decide) (.inr rfl) h (hj 5)
  obtain ⟨g,hg,hk⟩ := order_witness (by omega : 2*e ≠ 0) (double_strand hx h₂ hP hI)
  refine ⟨hd',g,?_,hk⟩
  by_contra hne
  rcases drop_order he hg hne with h|⟨k,m,hl,hm,he',h⟩
  · obtain ⟨b,_,hb⟩ := (hk e).mp h
    exact two_nonprincipal hd' hP (principal_cancel hx ((mul_comm (I^e) P).trans hI) ⟨b,hb⟩)
  · obtain ⟨b,_,hb⟩ := (hk (2*k)).mp h
    exact no_loss hd ha hP hI hα hl hm he' ⟨b,hb⟩

end Order

section Gauss

open Zsqrtd

abbrev Quad (d : ℕ) := Zsqrtd (-(2*(d:ℤ)))

def lattice (d c : ℕ) (b : ℤ) : Ideal (Quad d) :=
  Ideal.span {(c:Quad d),⟨b,1⟩}

def conjugate {d : ℕ} (J : Ideal (Quad d)) : Ideal (Quad d) :=
  Ideal.map (starRingEnd (Quad d)) J

def represents {d : ℕ} (I : Ideal (Quad d)) (c : ℕ) (b : ℤ) : Prop :=
  (∃ w : Quad d, w ≠ 0 ∧ I * lattice d c b = Ideal.span {w}) ∧
  lattice d c b * conjugate (lattice d c b) = Ideal.span {(c:Quad d)}

variable {d : ℕ}

lemma conj_mul (I J : Ideal (Quad d)) :
    conjugate (I*J) = conjugate I * conjugate J := Ideal.map_mul _ _ _

lemma conj_pow (I : Ideal (Quad d)) (m : ℕ) :
    conjugate (I^m) = conjugate I ^ m := by
  unfold conjugate
  rw [Ideal.map_pow]

lemma conj_one (x : Quad d) :
    conjugate (Ideal.span {x}) = Ideal.span {star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]

lemma conj_pair (c : ℕ) (x : Quad d) :
    conjugate (Ideal.span {(c:Quad d),x}) = Ideal.span {(c:Quad d),star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,starRingEnd_apply]

lemma conj_lattice (d c : ℕ) (b : ℤ) :
    conjugate (lattice d c b) = lattice d c (-b) := by
  unfold lattice
  rw [conj_pair,show star (⟨b,1⟩ : Quad d) = -(⟨-b,1⟩ : Quad d) by
    ext <;> simp,Ideal.span_pair_neg]

lemma nonzero_scalar {a : ℕ} (ha : 0 < a) : (a:Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.re h
  simp at hh
  omega

lemma nonzero_second (d : ℕ) (b : ℤ) : (⟨b,1⟩ : Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.im h
  norm_num at hh

lemma norm_pair {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    (⟨b,1⟩ : Quad d) * ⟨-b,1⟩ = -((k:Quad d)*c) := by
  ext <;> simp
  linarith

lemma lattice_shift (d c : ℕ) (b t : ℤ) :
    lattice d c (b+c*t) = lattice d c b := by
  unfold lattice
  have h : (⟨b+(c:ℤ)*t,1⟩ : Quad d) = ⟨b,1⟩ + (c:Quad d)*(t:ℤ) := by
    ext <;> simp
  rw [h,Ideal.span_pair_add_left_mul]

lemma lattice_step {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    Ideal.span {(⟨b,1⟩ : Quad d)} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := by
  unfold lattice
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton,norm_pair hn,Ideal.span_singleton_neg]
  rw [mul_comm (⟨b,1⟩ : Quad d) (k:Quad d),sup_comm]

lemma shift_rep {I : Ideal (Quad d)} {c : ℕ} {b : ℤ}
    (hi : represents I c b) (t : ℤ) : represents I c (b+c*t) := by
  unfold represents
  rw [lattice_shift]
  exact hi

lemma swap_rep [IsDomain (Quad d)] {I : Ideal (Quad d)} {c k : ℕ} {b : ℤ}
    (hi : represents I c b) (hk : 0 < k) (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    represents I k (-b) := by
  obtain ⟨⟨w,hw,hI⟩,hN⟩ := hi
  let q : Quad d := ⟨b,1⟩
  have hq : q ≠ 0 := nonzero_second d b
  have h₁ : Ideal.span {q} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := lattice_step hn
  have h₂ : Ideal.span {star q} * conjugate (lattice d k (-b)) =
      Ideal.span {(k:Quad d)} * conjugate (lattice d c b) := by
    have h := congrArg conjugate h₁
    rwa [conj_mul,conj_mul,conj_one,conj_one,star_natCast] at h
  have hh : Ideal.span {q} * (I*lattice d k (-b)) = Ideal.span {(k:Quad d)*w} := by
    rw [mul_left_comm _ I,h₁,mul_left_comm I,hI,Ideal.span_singleton_mul_span_singleton]
  have hnz : (k:Quad d)*w ≠ 0 := mul_ne_zero (nonzero_scalar hk) hw
  obtain ⟨u,hu⟩ := principal_cancel hnz hh ⟨q,rfl⟩
  have hu' : u ≠ 0 := by
    rw [hu,Ideal.span_singleton_mul_span_singleton] at hh
    intro e
    rw [e,mul_zero,Ideal.span_singleton_eq_bot.mpr rfl] at hh
    exact hnz (Ideal.span_singleton_eq_bot.mp hh.symm)
  refine ⟨⟨u,hu',hu⟩,?_⟩
  have hz : q*star q ≠ 0 := mul_ne_zero hq (star_ne_zero.mpr hq)
  apply (Ideal.span_singleton_mul_right_inj hz).mp
  rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm,hN]
  have hqq : q*star q = (k:Quad d)*c := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have H : q.norm=(k:ℤ)*c := by dsimp [q,Zsqrtd.norm_def];linarith
    rw [H];push_cast;rfl
  rw [Ideal.span_singleton_mul_span_singleton q (star q),hqq,
      ← Ideal.span_singleton_mul_span_singleton]
  ac_rfl

lemma reduce_small [IsDomain (Quad d)] {I : Ideal (Quad d)} (hd : 0 < d) (hu : d ≤ 300)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (h : represents I a b)
    (hn : (a:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (c : ℕ) (r : ℤ), 0 < c ∧ c ≤ 28 ∧ 2*r.natAbs ≤ c ∧
      (c:ℤ)^2 ≤ r^2+2*(d:ℤ) ∧ (c:ℤ) ∣ r^2+2*(d:ℤ) ∧ represents I c r := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let r := b.bmod a
    have hr : r = b+(a:ℤ)*(-(b.bdiv a)) := by
      unfold r
      rw [Int.bmod_eq_self_sub_mul_bdiv]
      ring
    have hh : represents I a r := by rw [hr];exact shift_rep h _
    have h0 : 2*r.natAbs ≤ a := by
      have h1 := Int.le_bmod (x:=b) ha
      have h2 := Int.bmod_lt (x:=b) ha
      unfold r
      omega
    have hx : (a:ℤ) ∣ r^2 + 2*(d:ℤ) := by
      obtain ⟨q,hq⟩ := hn
      refine ⟨q-2*b*(b.bdiv a)+a*(b.bdiv a)^2,?_⟩
      rw [hr]
      linear_combination hq
    by_cases hl : (a:ℤ)^2 ≤ r^2+2*(d:ℤ)
    · have hk : (2*r)^2 ≤ (a:ℤ)^2 := by
        have h₁ : 0 ≤ (a:ℤ)-2*r := by omega
        have h₂ : 0 ≤ (a:ℤ)+2*r := by omega
        nlinarith only [mul_nonneg h₁ h₂]
      have hb : a ≤ 28 := by
        by_contra! hlarge
        have hg : (29:ℤ) ≤ a := by omega
        have hD : (d:ℤ) ≤ 300 := by omega
        nlinarith only [hl,hk,hD,hg]
      exact ⟨a,r,ha,hb,h0,hl,hx,hh⟩
    obtain ⟨q,hq⟩ := hx
    have hm : (0:ℤ) < a := by omega
    have hqpos : 0 < q := by
      by_contra! hq'
      have hD : (0:ℤ) < d := by omega
      nlinarith only [hq,sq_nonneg r,hD,mul_nonpos_of_nonneg_of_nonpos hm.le hq']
    have hqsmall : q < (a:ℤ) := by
      apply (mul_lt_mul_iff_right₀ hm).mp
      rw [← hq,← sq]
      exact lt_of_not_ge hl
    let k := q.toNat
    have hk : (k:ℤ) = q := by unfold k;omega
    have hstep : r^2+2*(d:ℤ)=(a:ℤ)*k := by rw [hk,hq]
    refine ih k (by omega) (by omega) (swap_rep hh (by omega : 0 < k) hstep) ?_
    exact ⟨a,by rw [neg_sq,hstep,mul_comm]⟩

lemma initial_rep {a u e : ℕ} (ha : Odd a) (he : 0 < e) (hs : d*u^2+2=a^e) :
    represents (Ideal.span {(a:Quad d),⟨2,(u:ℤ)⟩}) a ((d:ℤ)*u) ∧
      (a:ℤ) ∣ ((d:ℤ)*u)^2+2*(d:ℤ) := by
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  let r : Quad d := ⟨(d:ℤ)*u,1⟩
  have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (ha.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have ht : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Quad d)^e := by
    have hh : α.norm=2*(a:ℤ)^e := by dsimp [α,Zsqrtd.norm_def];linarith
    rw [← Zsqrtd.norm_eq_mul_conj,hh]
    push_cast
    rfl
  have hp : (a:Quad d) ∣ (a:Quad d)^e := dvd_pow_self _ he.ne'
  have hprod : I * conjugate I = Ideal.span {(a:Quad d)} := by
    change I * conjugate (Ideal.span {(a:Quad d),α}) = _
    rw [conj_pair]
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨l,m,rfl⟩ := Ideal.mem_span_pair.mp hy
      apply Ideal.mem_span_singleton.mpr
      obtain ⟨v,hv⟩ := hp
      refine ⟨i*l*a+i*m*star α+j*l*α+2*j*m*v,?_⟩
      rw [hv] at hn
      linear_combination (j*m)*hn
    let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
    apply (Ideal.span_singleton_le_iff_mem (I*J)).mpr
    have hm : α*a ∈ I*J := Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hu : star α*a ∈ I*J := by
      rw [mul_comm (star α) (a:Quad d)]
      exact Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _)
    have hf := (I*J).add_mem hm hu
    rw [← add_mul,ht] at hf
    have h4 : IsCoprime (a:Quad d) 4 := by
      convert (show IsCoprime (a:Quad d) ((2:Quad d)^2) from hco.pow_right) using 1
      norm_num
    exact combine h4 (Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)) hf
  have heq : lattice d a ((d:ℤ)*u) = conjugate I := by
    change Ideal.span {(a:Quad d),r} = conjugate (Ideal.span {(a:Quad d),α})
    rw [conj_pair]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
      have hu : 2*r ∈ J := by
        rw [show 2*r=(⟨0,1⟩ : Quad d)*star α by ext <;> simp [r,α];ring]
        exact J.mul_mem_left _ (mem_second _ _)
      exact combine hco (J.mul_mem_right r (mem_first _ _)) hu
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),r}
      have hp' : (a:Quad d)^e ∈ J :=
        (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hp)
      have hi : star α = (a:Quad d)^e - (u:Quad d)*r := by
        rw [show (a:Quad d)^e=(((a:ℤ)^e:ℤ):Quad d) by push_cast;rfl]
        ext
        · rw [re_sub,re_intCast]
          simp [α,r]
          linarith
        · rw [im_sub,im_intCast]
          simp [α,r]
      rw [hi]
      exact J.sub_mem hp' (J.mul_mem_left _ (mem_second _ _))
  constructor
  · unfold represents
    rw [heq]
    have heq' : conjugate (conjugate I) = I := by
      change conjugate (conjugate (Ideal.span {(a:Quad d),α})) = _
      rw [conj_pair,conj_pair,star_star]
    rw [heq',mul_comm (conjugate I) I]
    exact ⟨⟨_,nonzero_scalar ha.pos,hprod⟩,hprod⟩
  · have hh : (a:ℤ) ∣ (a:ℤ)^e := dvd_pow_self _ he.ne'
    rw [show ((d:ℤ)*u)^2+2*(d:ℤ)=(d:ℤ)*(a:ℤ)^e by rw [← h];ring]
    exact dvd_mul_of_dvd_right hh _

end Gauss

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-69512.lean#L1265-L1301 (via LTS Wiki)
private lemma ideal_span_pair_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (I : Ideal R) (h : ∀ i j : ℕ, i + j = n → a ^ i * b ^ j ∈ I) :
    Ideal.span ({a, b} : Set R) ^ n ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero]
    have h1 := h 0 0 rfl
    simp only [pow_zero, mul_one] at h1
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact h1
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    have hxa : x * a ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {a} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h (i + 1) j (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hxb : x * b ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {b} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h i (j + 1) (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hcolon : Ideal.span ({a, b} : Set R) ≤ Submodule.colon I {x} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxa
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxb
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hcolon hy)
section Certificate
open Zsqrtd

variable {d : ℕ}

lemma norm_sandwich [IsDomain (Quad d)] {J : Ideal (Quad d)} {x : Quad d}
    {n : Quad d} (hn : n ≠ 0) (hN : (x.norm : Quad d) = n)
    (hp : J * conjugate J = Ideal.span {n})
    (hc : Ideal.span {star x} * J ≤ Ideal.span {n}) :
    J = Ideal.span {x} := by
  have he : star x * x = n := by rw [mul_comm,← Zsqrtd.norm_eq_mul_conj,hN]
  have hz : star x ≠ 0 := fun h => hn (by rw [← he,h,zero_mul])
  have hle : J ≤ Ideal.span {x} := by
    apply (Ideal.span_singleton_mul_right_mono hz).mp
    rw [Ideal.span_singleton_mul_span_singleton,he]
    exact hc
  have hbar : conjugate J ≤ Ideal.span {star x} := by
    rw [← conj_one]
    exact Ideal.map_mono hle
  refine le_antisymm hle ((Ideal.span_singleton_mul_right_mono hz).mp ?_)
  rw [Ideal.span_singleton_mul_span_singleton,he,← hp,mul_comm J (conjugate J)]
  exact Ideal.mul_mono_left hbar

def chain (d c : ℕ) (b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,_,_ => true
  | m+1,x,y =>
    let U := x*b - 2*(d:ℤ)*y
    let V := x + y*b
    (U % (c:ℤ) == 0) && (V % (c:ℤ) == 0) &&
      chain d c b m (U/(c:ℤ)) (V/(c:ℤ))

lemma chain_div {c n : ℕ} {b x y : ℤ} (h : chain d c b n x y = true)
    (j : ℕ) (hj : j ≤ n) :
    (c:Quad d)^j ∣ ⟨x,y⟩ * (⟨b,1⟩ : Quad d)^j := by
  induction n generalizing j x y with
  | zero =>
    have : j=0 := by omega
    simp [this]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [chain,Bool.and_eq_true,beq_iff_eq] at h
      let U := x*b - 2*(d:ℤ)*y
      let V := x + y*b
      have hx : (c:ℤ) ∣ U := Int.dvd_of_emod_eq_zero h.1.1
      have hy : (c:ℤ) ∣ V := Int.dvd_of_emod_eq_zero h.1.2
      have he : (⟨x,y⟩ : Quad d) * ⟨b,1⟩ =
          (c:Quad d) * ⟨U/(c:ℤ),V/(c:ℤ)⟩ := by
        ext
        · simp only [re_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hx]
          unfold U
          ring
        · simp only [im_mul,re_natCast,im_natCast,zero_mul,add_zero,Int.mul_ediv_cancel' hy]
          unfold V
          ring
      rw [pow_succ',pow_succ' (⟨b,1⟩ : Quad d),← mul_assoc,he,mul_assoc]
      exact mul_dvd_mul_left _ (ih h.2 j (by omega))

lemma chain_bound {c n : ℕ} {b x y : ℤ} (h : chain d c b n x (-y) = true) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * (lattice d c b)^n ≤
      Ideal.span {(c:Quad d)^n} := by
  let V : Ideal (Quad d) := Ideal.span {(c:Quad d)^n}
  let w := star (⟨x,y⟩ : Quad d)
  have hh : lattice d c b ^ n ≤ Submodule.colon V {w} := by
    unfold lattice
    apply ideal_span_pair_pow_le
    intro i j hij
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm _ w,mul_left_comm]
    apply Ideal.mem_span_singleton.mpr
    rw [← hij,pow_add]
    exact mul_dvd_mul_left _ (chain_div h j (by omega))
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  simpa [w,smul_eq_mul,mul_comm] using Submodule.mem_colon_singleton.mp (hh hz)

lemma verify_power [IsDomain (Quad d)] {I : Ideal (Quad d)} {c n : ℕ} {b x y : ℤ}
    (hc : 0 < c) (hi : represents I c b)
    (hN : x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n) (h : chain d c b n x (-y) = true) :
    ∃ w : Quad d, w ≠ 0 ∧ I^n = Ideal.span {w} := by
  let J := lattice d c b
  let z : Quad d := ⟨x,y⟩
  have hz : (z.norm:Quad d) = (c:Quad d)^n := by
    have h₁ : z.norm=(c:ℤ)^n := by dsimp [z,Zsqrtd.norm_def];linarith
    rw [h₁];push_cast;rfl
  have hJ : J ^ n = Ideal.span {z} := by
    apply norm_sandwich (pow_ne_zero n (nonzero_scalar hc)) hz _ (chain_bound h)
    rw [conj_pow,← mul_pow,show J * conjugate J = _ from hi.2,Ideal.span_singleton_pow]
  obtain ⟨η,hη,he⟩ := hi.1
  have hp : J^n * I^n = Ideal.span {η^n} := by
    rw [← mul_pow,mul_comm J I,show I*J = _ from he,Ideal.span_singleton_pow]
  obtain ⟨w,hw⟩ := principal_cancel (pow_ne_zero n hη) hp ⟨z,hJ⟩
  refine ⟨w,?_,hw⟩
  intro h0
  rw [hw,h0,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.mul_bot] at hp
  exact (pow_ne_zero n hη) (Ideal.span_singleton_eq_bot.mp hp.symm)

end Certificate

section Trace
open Zsqrtd

variable {d c e : ℕ} {b : ℤ}

lemma fixed_two (d u : ℕ) :
    conjugate (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}) =
      Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} := by
  let α : Quad d := ⟨2,u⟩
  have h : conjugate (Ideal.span {(2:Quad d),α}) = Ideal.span {(2:Quad d),star α} := by
    simpa only [Nat.cast_ofNat] using conj_pair 2 α
  have he : star α = -(α-2*2) := by ext <;> norm_num [α]
  rw [he,Ideal.span_pair_neg,Ideal.span_pair_sub_left_mul] at h
  exact h

lemma even_multiple {x y : ℤ} (hx : 2 ∣ x) (u : ℕ) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} ≤
      Ideal.span {(2:Quad d)} := by
  obtain ⟨k,rfl⟩ := hx
  rw [Ideal.span_insert,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,sup_le_iff]
  constructor
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
      (dvd_mul_left _ _))
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    refine ⟨⟨2*k+d*y*u,k*u-y⟩,?_⟩
    ext <;> simp <;> ring

lemma verify_ram [IsDomain (Quad d)] {I : Ideal (Quad d)} {x y : ℤ} {u : ℕ}
    (hc : Odd c) (hi : represents I c b) (hx : 2 ∣ x)
    (hN : x*x+2*(d:ℤ)*y*y=2*(c:ℤ)^e) (h : chain d c b e x (-y) = true)
    (hP : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} ^ 2 = Ideal.span {2}) :
    Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * lattice d c b ^ e =
      Ideal.span {(⟨x,y⟩ : Quad d)} := by
  let P : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}
  let J := lattice d c b
  let z : Quad d := ⟨x,y⟩
  have hco : IsCoprime (c:Quad d) 2 := by
    have h' := (hc.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using h'
  have hnz : (2:Quad d)*(c:Quad d)^e ≠ 0 :=
    mul_ne_zero (by simp)
      (pow_ne_zero e (nonzero_scalar hc.pos))
  have hz : (z.norm:Quad d) = 2*(c:Quad d)^e := by
    have h₁ : z.norm=2*(c:ℤ)^e := by dsimp [z,Zsqrtd.norm_def];linarith
    rw [h₁];push_cast;rfl
  change P * J^e = Ideal.span {z}
  apply norm_sandwich hnz hz
  · have hf : conjugate P=P := fixed_two _ _
    rw [conj_mul,hf,conj_pow,mul_mul_mul_comm,← sq,← mul_pow,show P^2=_ from hP,
      show J * conjugate J = _ from hi.2,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  · have h2 : Ideal.span {star z} * (P*J^e) ≤ Ideal.span {(2:Quad d)} := by
      rw [← mul_assoc]
      exact Ideal.mul_le_left.trans (even_multiple hx u)
    have hC : Ideal.span {star z} * (P*J^e) ≤ Ideal.span {(c:Quad d)^e} := by
      rw [mul_comm P,← mul_assoc]
      exact Ideal.mul_le_left.trans (chain_bound h)
    intro w hw
    apply Ideal.mem_span_singleton.mpr
    exact (show IsCoprime (2:Quad d) ((c:Quad d)^e) from hco.symm.pow_right).mul_dvd
      (Ideal.mem_span_singleton.mp (h2 hw)) (Ideal.mem_span_singleton.mp (hC hw))

end Trace

section PowerTrace
open Zsqrtd

lemma real_identity {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ}
    {I : Ideal (Quad d)} (hd : 0 < d) (he : Odd e) (hi : represents I c b)
    (hp : (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    {δ : Quad d}
    (hj : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * (lattice d c b)^e = Ideal.span {δ}) :
    ∃ η : Quad d, (star δ * η^e).re = δ.norm := by
  let P : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}
  let J := lattice d c b
  let α : Quad d := ⟨2,u⟩
  obtain ⟨w,_,hw⟩ := hi.1
  have hh : Ideal.span {α*δ} = Ideal.span {2*w^e} := by
    rw [← Ideal.span_singleton_mul_span_singleton,← show P * I^e = Ideal.span {α} from ha,
      ← show P * J^e = Ideal.span {δ} from hj,mul_mul_mul_comm,← sq,← mul_pow,
      show P^2=_ from hp,show I*J = _ from hw,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  have ht : ∃ η : Quad d, 2*η^e = α*δ := by
    rcases sign_unit (by omega : -(2*(d:ℤ)) ≤ -2) v with h|h
    · rw [h,mul_one] at hv
      exact ⟨w,hv⟩
    · rw [h,mul_neg_one] at hv
      exact ⟨-w,by rw [he.neg_pow,mul_neg,hv]⟩
  obtain ⟨η,hη⟩ := ht
  have hh' : (2:Quad d)*(star δ*η^e) = α*(δ.norm:Quad d) := by
    rw [Zsqrtd.norm_eq_mul_conj,← mul_assoc α δ (star δ),← hη]
    ring
  have hh'' := congrArg Zsqrtd.re hh'
  refine ⟨η,?_⟩
  rw [Zsqrtd.re_mul,Zsqrtd.re_mul α,Zsqrtd.im_intCast,Zsqrtd.re_intCast,
    Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,show α.re=2 from rfl] at hh''
  norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at hh''
  linarith only [hh'']

end PowerTrace

section Finite

abbrev Record := ℕ × ℕ × ℕ × ℤ × ℤ

def gate (d c b n : ℕ) : Bool := decide (
    (18 ∣ n → d = 181 ∨ (d=293 ∧
      ((c=5 ∧ b=2) ∨ (c=13 ∧ b=5) ∨ (c=23 ∧ b=9)))) ∧
    (30 ∣ n → d=283 ∧
      ((c=3 ∧ b=1) ∨ (c=14 ∧ b=6) ∨ (c=18 ∧ b=8) ∨ (c=19 ∧ b=2))) ∧
    ¬ 50 ∣ n)

def correct (d : ℕ) (r : Record) : Bool :=
  let (c,b,n,x,y) := r
  (x*x + 2*(d:ℤ)*y*y == (c:ℤ)^n) &&
    chain d c (b:ℤ) n x (-y) && chain d c (-(b:ℤ)) n x y && gate d c b n

def covers (d : ℕ) (t : List Record) : Bool :=
  t.all (correct d) &&
    (List.range 29).all fun c =>
      (List.range (c/2+1)).all fun b =>
        !(decide (0 < c ∧ c^2 ≤ b^2+2*d ∧ c ∣ b^2+2*d)) ||
          t.any fun r => (r.1 == c && r.2.1 == b)

def covered (d : ℕ) : Prop := ∃ t : List Record, covers d t = true

lemma read_table {d c : ℕ} {b : ℤ} (ht : covered d) (hc : 0 < c) (hu : c ≤ 28)
    (hb : 2*b.natAbs ≤ c) (hn : (c:ℤ)^2 ≤ b^2+2*(d:ℤ))
    (hm : (c:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (n : ℕ) (x y : ℤ), x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n ∧
      chain d c b n x (-y) = true ∧ gate d c b.natAbs n = true := by
  obtain ⟨t,ht⟩ := ht
  unfold covers at ht
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  obtain ⟨hv,hw⟩ := ht
  have hi := hw c (by omega)
  have hj := hi b.natAbs (by omega)
  have hz : ((b.natAbs:ℕ):ℤ)^2 = b^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hn' : c^2 ≤ b.natAbs^2+2*d := by
    have h : (c:ℤ)^2 ≤ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hn
    exact_mod_cast h
  have hm' : c ∣ b.natAbs^2+2*d := by
    have h : (c:ℤ) ∣ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hm
    exact_mod_cast h
  simp only [hc,hn',hm',and_self,decide_true,Bool.not_true,Bool.false_or] at hj
  rw [List.any_eq_true] at hj
  obtain ⟨⟨c',b',n,x,y⟩,hr,he⟩ := hj
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,rfl⟩ := he
  have hr' := hv _ hr
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at hr'
  obtain ⟨⟨⟨hx,h₁⟩,h₂⟩,hg⟩ := hr'
  rcases le_or_gt 0 b with h|h
  · exact ⟨n,x,y,hx,by simpa only [Int.natCast_natAbs,abs_of_nonneg h] using h₁,hg⟩
  · refine ⟨n,x,-y,?_,?_,hg⟩
    · rw [show 2*(d:ℤ)*(-y)*(-y)=2*(d:ℤ)*y*y by ring,hx]
    · simpa only [Int.natCast_natAbs,abs_of_neg h,neg_neg] using h₂

end Finite

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_3 : covered 3 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_5 : covered 5 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_7 : covered 7 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,4,-5,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_11 : covered 11 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_13 : covered 13 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,3,1,1),
    (5,2,6,109,12)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_15 : covered 15 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_17 : covered 17 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,4,9,4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_19 : covered 19 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,6,-11,4),
    (6,2,3,8,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_21 : covered 21 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_23 : covered 23 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,4,21,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_29 : covered 29 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_31 : covered 31 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-19,-10),
    (6,2,8,-304,160),
    (7,1,4,13,6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_33 : covered 33 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,4,-19,-2),
    (6,0,2,6,0),
    (7,2,4,-5,-6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_35 : covered 35 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,0,2,7,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_37 : covered 37 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,5,13,1),
    (5,1,10,-2869,-144),
    (6,2,10,-3040,832),
    (9,4,5,-95,-26)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_39 : covered 39 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_41 : covered 41 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,3,4,33,4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_43 : covered 43 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,157,-20),
    (5,2,10,-2351,222),
    (6,2,5,80,4),
    (9,2,5,-157,-20)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_47 : covered 47 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-531,34),
    (7,2,4,45,-2),
    (10,4,8,8496,544)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_51 : covered 51 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_53 : covered 53 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,6,19,12),
    (10,2,3,24,2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_55 : covered 55 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,6,-17,-2),
    (5,0,2,5,0),
    (6,2,6,136,-16),
    (7,3,6,-233,-24),
    (9,4,3,-17,-2),
    (10,0,2,10,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_57 : covered 57 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,4,13,-2),
    (6,0,2,6,0),
    (10,4,4,-52,-8)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_59 : covered 59 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,3,15,1),
    (11,5,6,269,-120)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_61 : covered 61 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,5,11,-1),
    (6,2,10,32,-704),
    (7,2,10,-3811,-1482),
    (9,2,5,1,-22)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_65 : covered 65 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_67 : covered 67 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,1163,-160),
    (5,1,14,19561,-6534),
    (6,2,7,256,-40),
    (9,1,7,1163,-160),
    (10,4,7,-1936,216),
    (11,3,14,9500285,1469832)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_69 : covered 69 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,3,4,43,-2),
    (11,4,4,-29,-10)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_71 : covered 71 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,1,4,21,10)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_73 : covered 73 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,65,-4),
    (5,2,16,145199,30012),
    (6,2,8,1040,64),
    (7,1,16,5763505,-10116),
    (9,4,4,65,-4),
    (10,2,16,37170944,7683072),
    (13,6,16,-361017745,60538836)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_77 : covered 77 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,4,3,-2),
    (7,0,2,7,0),
    (10,4,4,-12,-8),
    (11,0,2,11,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_79 : covered 79 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-77,-2),
    (6,2,8,1232,-32),
    (9,2,4,77,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_83 : covered 83 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,10,2959,-78),
    (7,3,5,129,1),
    (10,2,5,312,-4),
    (13,4,10,-351207,-9350)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_85 : covered 85 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,6,7,-2),
    (5,0,2,5,0),
    (6,2,6,-56,-16),
    (9,1,3,7,-2),
    (10,0,2,10,0),
    (13,5,6,-2053,60)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_87 : covered 87 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,6,67,-8),
    (6,0,2,6,0),
    (7,1,3,13,-1),
    (10,4,6,-536,-64),
    (14,6,6,40,-208)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_89 : covered 89 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,8,-2223,68),
    (11,3,4,57,8),
    (13,2,8,19839,-1540)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_91 : covered 91 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,6,1,-2),
    (6,2,6,-8,-16),
    (7,0,2,7,0),
    (9,4,3,1,-2),
    (11,4,6,307,96),
    (13,0,2,13,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_93 : covered 93 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-61,-8),
    (6,0,2,6,0),
    (10,2,3,16,-2),
    (11,1,6,-835,-76),
    (13,3,6,2135,-38)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_95 : covered 95 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_97 : covered 97 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,5,7,1),
    (5,1,20,-8998249,272436),
    (6,2,10,4640,448),
    (7,3,20,155505935,16930752),
    (9,2,5,145,14),
    (10,4,20,-9214206976,-278974464),
    (11,2,10,159305,-1698),
    (13,1,4,25,12),
    (14,4,20,159238077440,-17337090048)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_101 : covered 101 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,6,141,22),
    (14,6,3,44,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_103 : covered 103 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,20,485,-4114),
    (5,2,20,-6443051,511302),
    (6,2,20,496640,4212736),
    (7,2,5,11,9),
    (9,1,10,485,-4114),
    (10,2,20,-6597684224,523573248),
    (11,5,4,85,6),
    (14,2,10,-530080,6336),
    (15,7,5,-857,-11)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_105 : covered 105 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (10,0,2,10,0),
    (14,0,2,14,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_107 : covered 107 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,6,-89,6),
    (10,4,3,12,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_109 : covered 109 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,5,5,-1),
    (6,2,10,6176,-320),
    (9,4,5,193,10),
    (13,4,10,255971,-18216)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_111 : covered 111 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,3,3,11,-1),
    (11,3,6,1037,56),
    (13,5,6,1429,-112),
    (14,4,6,808,-176)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_113 : covered 113 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-399,-32),
    (10,2,8,-6384,-512),
    (11,4,4,105,-4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_115 : covered 115 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-13,-16),
    (5,0,2,5,0),
    (6,2,5,64,-4),
    (7,1,10,-16727,108),
    (9,2,5,-13,16),
    (10,0,2,10,0),
    (11,1,10,78241,9282),
    (13,2,10,-56423,24198),
    (14,6,10,-535264,-3456),
    (15,5,10,-40625,50000)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_119 : covered 119 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (11,2,4,117,-2),
    (13,3,4,-69,-10),
    (14,0,2,14,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_123 : covered 123 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,121,-2),
    (6,0,2,6,0),
    (10,2,3,4,2),
    (13,1,6,-1903,-70),
    (15,3,6,-3267,-54)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_127 : covered 127 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,16,5885,182),
    (5,1,16,-219229,20286),
    (6,2,16,1506560,-46592),
    (9,4,8,5885,182),
    (10,4,16,-56122624,-5193216),
    (15,1,4,29,14),
    (15,4,8,38179,2086)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_129 : covered 129 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,1,4,-37,-2),
    (14,6,4,148,-8)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_131 : covered 131 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,3,9,1),
    (14,2,6,1448,-144)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_133 : covered 133 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-205,8),
    (5,2,10,3049,42),
    (6,2,10,-6560,-256),
    (7,0,2,7,0),
    (9,2,5,-205,-8),
    (10,2,10,97568,1344),
    (11,3,5,-255,-19),
    (14,0,2,14,0),
    (15,2,10,535669,33002),
    (15,7,10,714421,-15782)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_137 : covered 137 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,12,-15351,-176),
    (10,4,12,-982464,11264),
    (11,1,6,1135,-42),
    (13,5,4,105,8),
    (17,7,3,-23,4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_139 : covered 139 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,1909,64),
    (6,2,7,512,-8),
    (7,3,7,895,9),
    (9,1,7,1909,64),
    (14,4,14,99648896,-2062080),
    (18,8,14,-320715904,31277056)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_141 : covered 141 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,2,4,67,6),
    (13,2,4,-19,10)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_143 : covered 143 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,6,73,-6),
    (7,1,6,57,-20),
    (10,2,6,584,-48),
    (11,0,2,11,0),
    (13,0,2,13,0),
    (14,6,3,40,2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_145 : covered 145 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,47,14),
    (5,0,2,5,0),
    (6,2,5,56,4),
    (7,2,10,-16717,-102),
    (9,4,5,47,14),
    (10,0,2,10,0),
    (13,3,10,341597,8544),
    (14,2,10,-534944,-3264),
    (15,5,10,146875,-43750),
    (17,4,10,482833,78408)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_149 : covered 149 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,1,6,-1899,64),
    (17,5,3,-61,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_151 : covered 151 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,-427,-34),
    (6,2,12,-27328,2176),
    (9,2,6,-427,34),
    (13,6,4,133,-6),
    (17,2,3,9,-4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_155 : covered 155 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0),
    (11,3,4,-59,6),
    (17,8,4,-269,-6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_157 : covered 157 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,13,107,71),
    (5,1,26,676073579,57357984),
    (6,2,26,12873113600,124469248),
    (7,1,26,49761692093,4691520450),
    (9,1,13,1571425,-15194),
    (10,4,13,-2787328,84288),
    (11,4,13,3955785,245173),
    (14,6,13,24508800,-784064),
    (15,1,26,-1336049047473419,-79861508047874),
    (15,4,26,-788748800286731,100406031966526),
    (17,3,13,-41618829,5101658),
    (18,8,26,-19635300212088832,-391188176076800)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_159 : covered 159 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,2,3,5,-1),
    (11,1,6,-1319,-10),
    (14,2,6,2344,80),
    (19,9,6,6709,-80)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_161 : covered 161 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (13,4,4,153,-4),
    (14,0,2,14,0),
    (17,1,4,33,16)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_163 : covered 163 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,-26603,9700),
    (5,2,22,18070009,-2512338),
    (6,2,11,12416,-800),
    (9,4,11,-26603,9700),
    (10,2,11,177472,14496),
    (11,2,22,-252247107245,-7383896064),
    (13,5,22,1275616329937,-69719900970),
    (15,2,11,2921899,18557),
    (15,7,11,-770051,157207),
    (18,4,22,-61369590560768,-1056969113600)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_165 : covered 165 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (10,0,2,10,0),
    (11,0,2,11,0),
    (15,0,2,15,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_167 : covered 167 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,12,-741,854),
    (7,3,3,3,1),
    (10,4,12,47424,54656),
    (13,2,4,165,-2),
    (14,4,6,2600,48)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_173 : covered 173 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,10,-11,-168),
    (7,2,10,8157,-790),
    (10,2,5,-224,-12),
    (14,2,5,632,-20)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_177 : covered 177 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,8,-389,26),
    (6,0,2,6,0),
    (10,4,8,-6224,-416),
    (11,3,4,115,-2),
    (13,6,8,-5,1518),
    (15,6,8,-31509,2106),
    (19,8,4,-125,-18)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_179 : covered 179 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,4,6,973,48),
    (17,4,3,-59,-2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_181 : covered 181 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,9,139,1),
    (6,2,18,9707008,-142336),
    (7,3,6,19,18),
    (9,4,9,18959,278),
    (11,1,9,43047,1181),
    (14,4,3,36,2),
    (18,4,18,169711038976,5397096448),
    (21,10,18,83880552677,-41512989556)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_183 : covered 183 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-119,-2),
    (6,0,2,6,0),
    (10,2,6,-952,-16),
    (15,3,3,9,3),
    (17,5,6,4237,130)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_185 : covered 185 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,1,6,-323,6),
    (10,0,2,10,0),
    (11,2,3,31,-1),
    (14,6,6,-2584,-48),
    (17,2,6,4337,120)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_187 : covered 187 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,2165,-16),
    (5,1,14,-25303,3822),
    (6,2,14,277120,2048),
    (7,2,14,241643,40710),
    (9,2,7,2165,16),
    (10,4,14,-3238784,-489216),
    (11,0,2,11,0),
    (13,4,14,43135583,-2356410),
    (14,2,14,30930304,5210880),
    (15,1,7,-10069,431),
    (15,4,7,-11147,-353),
    (17,0,2,17,0),
    (18,2,14,587709568,8867840),
    (19,5,14,-665746325,-30843252)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_191 : covered 191 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,5,8,-14259,-170),
    (17,3,4,-93,-14),
    (19,6,8,71757,5566)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_193 : covered 193 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,143,-10),
    (5,2,20,8410729,-252588),
    (6,2,5,40,-4),
    (9,1,5,143,-10),
    (10,2,20,8612586496,-258650112),
    (13,2,20,133986954695,-1651235796),
    (15,2,20,-126183906401,-28639409728),
    (15,7,4,161,8),
    (18,8,10,580832,-91520)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_195 : covered 195 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,3,4,29,-2),
    (10,0,2,10,0),
    (13,0,2,13,0),
    (14,4,4,-116,-8),
    (15,0,2,15,0),
    (17,1,4,211,-10),
    (19,3,4,-341,-6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_197 : covered 197 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,10,-421,-156),
    (10,4,5,208,12),
    (13,3,10,-361443,4280),
    (19,9,5,-1005,-61)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_199 : covered 199 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,20,-39547,2198),
    (6,2,20,-40496128,-2250752),
    (7,1,5,115,3),
    (9,4,10,-39547,2198),
    (11,3,20,-14896038517,-1064335062),
    (14,6,10,308576,-22080),
    (18,4,5,-1256,28),
    (19,1,4,37,18),
    (21,8,20,-15457613642357,314157603482)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_201 : covered 201 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,2,8,-949,110),
    (11,4,4,13,6),
    (13,1,8,19813,-1026),
    (14,2,8,-15184,1760),
    (19,4,4,-227,-14),
    (21,9,8,-76869,8910)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_203 : covered 203 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-509,18),
    (7,0,2,7,0),
    (10,2,8,-8144,288),
    (11,1,4,-5,6),
    (13,6,8,13315,-1254),
    (14,0,2,14,0),
    (17,6,8,27955,-3906),
    (22,10,4,-20,-24)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_205 : covered 205 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,1,4),
    (5,0,2,5,0),
    (6,2,8,16,-64),
    (9,2,4,1,-4),
    (10,0,2,10,0),
    (15,5,8,625,-2500),
    (17,7,8,41201,-3588),
    (18,2,4,4,-16)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_209 : covered 209 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,3,4,-27,-2),
    (11,0,2,11,0),
    (14,4,4,108,-8),
    (19,0,2,19,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_211 : covered 211 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-179,-8),
    (6,2,5,32,4),
    (9,1,5,-179,-8),
    (18,8,10,161056,-91648)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_213 : covered 213 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-17,-6),
    (6,0,2,6,0),
    (7,1,12,-83285,4026),
    (10,2,6,-136,-48),
    (11,5,12,900595,73914),
    (13,4,4,115,6),
    (14,6,12,-5330240,-257664),
    (15,3,6,-459,162),
    (17,4,4,5,14),
    (19,7,3,55,-3),
    (21,6,12,-60714765,-2934954)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_215 : covered 215 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,2,6,87,-16),
    (10,0,2,10,0),
    (13,5,6,2017,42),
    (14,2,3,32,2),
    (19,8,6,1569,322)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_217 : covered 217 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,-295,32),
    (5,1,6,1,6),
    (6,2,12,-18880,-2048),
    (7,0,2,7,0),
    (9,4,6,-295,32),
    (10,4,6,8,-48),
    (14,0,2,14,0),
    (15,1,12,-4442129,503476),
    (15,4,4,209,-4),
    (17,5,4,145,12),
    (18,4,3,64,-2),
    (21,7,12,-34706455,3764768)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_219 : covered 219 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (13,2,4,-23,8),
    (17,2,4,-143,-12)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_221 : covered 221 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,3,4,-87,4),
    (13,0,2,13,0),
    (17,0,2,17,0),
    (22,8,4,-348,-16)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_223 : covered 223 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,32,42906845,164186),
    (5,2,32,-21397601821,7153851702),
    (6,2,32,2811942993920,-10760093696),
    (7,3,8,1955,66),
    (9,2,16,42906845,-164186),
    (10,2,32,-1402313232941056,468834825142272),
    (11,4,32,-41343647070312515,949487142025374),
    (13,3,32,358587913629959555,26541868607586894),
    (14,4,8,31280,-1056),
    (15,2,4,221,-2),
    (15,7,16,-2001295421,75809902),
    (17,8,16,-6856379965,60846894),
    (18,2,16,10984152320,-42031616),
    (21,4,32,1051838421514440215875,45912832026337202014),
    (21,10,32,1193886706037358274435,-37319410025903015186)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_227 : covered 227 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,14,1399,-3666),
    (7,1,7,887,-9),
    (10,4,7,-2256,-104),
    (13,1,14,15441633,2854370),
    (14,6,14,95999360,2043648),
    (23,11,7,-57041,577)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_229 : covered 229 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,13,5,59),
    (6,2,26,-13060284416,-4833280),
    (7,2,26,54318422909,3748941414),
    (9,1,13,1594273,-590),
    (11,2,13,-775503,-272147),
    (13,6,26,172710099408109,11625952724796),
    (14,2,13,24886656,617024),
    (17,1,13,-82411593,2607056),
    (18,8,26,20820352767827968,15411135610880),
    (19,6,13,-128453003,7469415),
    (21,2,26,85585356097509077,6008883944438332),
    (21,5,26,-87611433995291237,5944788205405712)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_231 : covered 231 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (11,0,2,11,0),
    (14,0,2,14,0),
    (21,0,2,21,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_233 : covered 233 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-159,28),
    (10,2,8,-2544,448),
    (19,3,4,105,16)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_235 : covered 235 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-227,4),
    (5,0,2,5,0),
    (6,2,5,16,-4),
    (9,4,5,-227,4),
    (10,0,2,10,0),
    (11,5,10,-159359,-1074),
    (15,5,10,-709375,-12500),
    (18,4,10,-1408288,58112),
    (19,9,10,1697689,83142),
    (22,6,10,-5099488,34368)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_237 : covered 237 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,10,-2651,-76),
    (6,0,2,6,0),
    (7,3,10,-9895,624),
    (10,4,5,304,-4),
    (14,4,10,-316640,-19968),
    (15,6,10,-644193,-18468),
    (17,6,10,-1411957,6870),
    (19,1,5,-1115,-51),
    (21,3,10,-2404485,151632)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_239 : covered 239 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,4,8,-28083,-238),
    (17,7,4,-189,-10),
    (19,4,8,7821,5950)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_241 : covered 241 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-239,-2),
    (6,2,5,8,4),
    (7,1,20,208239793,8693544),
    (9,2,5,239,-2),
    (13,5,20,-64484684473,-5549978364),
    (14,6,20,-213237548032,8902189056),
    (18,2,10,1766176,-30592),
    (21,1,4,41,20),
    (21,8,20,-15499294421897,-280745531884)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_247 : covered 247 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,-1537,-70),
    (5,1,14,36743,-3102),
    (6,2,14,-196736,8960),
    (9,1,7,-1537,-70),
    (10,4,14,-4703104,-397056),
    (11,1,14,8291779,-793440),
    (13,0,2,13,0),
    (15,1,14,-163741151,2195764),
    (15,4,14,-50793169,7339784),
    (17,4,7,11637,746),
    (18,8,14,7453568,27543040),
    (19,0,2,19,0),
    (22,10,14,1061347712,101560320),
    (23,9,7,34509,2117)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_249 : covered 249 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (13,3,4,163,-2),
    (23,10,4,-197,-22)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_251 : covered 251 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,3,7,-905,-3),
    (11,2,14,-13669427,-619884),
    (14,4,14,-104256896,695040),
    (17,5,7,-5819,866),
    (19,7,14,-893726661,-718760),
    (22,2,7,19296,-2056)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_253 : covered 253 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,7,41,-1),
    (5,2,14,64831,1938),
    (6,2,14,150400,10496),
    (9,4,7,1175,-82),
    (10,2,14,8298368,248064),
    (11,0,2,11,0),
    (13,1,14,11901083,-2738880),
    (15,2,14,-4235071,7593292),
    (15,7,14,-156587921,3038992),
    (17,2,14,-391459445,-5469522),
    (18,4,14,258780032,24665600),
    (19,8,14,-415102789,-35192760),
    (22,0,2,22,0),
    (25,12,7,64831,1938)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_255 : covered 255 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,1,4,19,-2),
    (10,0,2,10,0),
    (13,6,4,-101,-6),
    (14,6,4,-76,-8),
    (15,0,2,15,0),
    (17,0,2,17,0),
    (21,6,4,-171,-18)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_257 : covered 257 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,16,-103329,16616),
    (7,2,16,-4629375,151528),
    (10,4,16,-26452224,-4253696),
    (11,5,8,10545,448),
    (14,2,16,-1185120000,38791168),
    (17,8,4,225,-8),
    (22,6,8,168720,-7168)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_259 : covered 259 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,67,-2),
    (6,2,8,-1072,-32),
    (7,0,2,7,0),
    (9,2,4,-67,-2),
    (14,0,2,14,0),
    (17,3,8,24371,-3510),
    (18,2,4,-268,-8),
    (21,7,8,160867,-4802)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_263 : covered 263 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,12,10149,-518),
    (10,2,12,649536,-33152),
    (17,1,3,-53,-2),
    (19,5,4,-165,-14),
    (23,7,6,-7433,420)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_265 : covered 265 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,1657,-62),
    (5,0,2,5,0),
    (6,2,7,496,8),
    (7,3,14,-318877,32982),
    (9,1,7,1657,-62),
    (10,0,2,10,0),
    (11,3,7,-1161,185),
    (13,4,14,60457963,729708),
    (14,4,14,-40816256,-4221696),
    (15,5,14,129453125,4843750),
    (18,8,14,90666112,26299904),
    (21,4,14,1612167709,34880800),
    (21,10,14,555409331,74421548),
    (22,8,14,2149290112,-54984960)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_267 : covered 267 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,10,-1681,114),
    (6,0,2,6,0),
    (10,4,5,152,-12),
    (11,4,10,-134885,3808),
    (13,5,10,227143,-12710),
    (15,6,10,-408483,27702),
    (19,6,10,-82355,107092),
    (22,4,5,-2176,28),
    (23,8,10,-2898155,248694)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_269 : covered 269 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,10,-3357,710),
    (11,1,5,367,-7),
    (14,6,5,568,20),
    (22,10,10,-3466464,-164416)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_271 : covered 271 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,24,-504883,-7126),
    (6,2,24,-2068000768,29188096),
    (7,2,6,199,12),
    (9,4,12,-504883,-7126),
    (13,2,24,17259426914003,672211958334),
    (14,2,3,24,-2),
    (17,6,4,253,-6),
    (18,4,12,-32312512,-456064),
    (19,3,8,129779,-510),
    (21,2,24,-6914033270101037,-107850024995494),
    (21,5,8,-37843,8194)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_273 : covered 273 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-83,-4),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (10,2,6,-664,-32),
    (11,2,6,785,46),
    (13,0,2,13,0),
    (14,0,2,14,0),
    (15,3,6,-2241,108),
    (17,7,6,4187,110),
    (19,9,6,-2059,280),
    (21,0,2,21,0),
    (22,2,3,92,2),
    (23,11,6,10375,272)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_277 : covered 277 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,11,289,13),
    (5,1,22,-34143901,1482984),
    (6,2,22,20695040,15388672),
    (9,2,11,10105,7514),
    (10,4,11,-122624,12384),
    (15,1,22,-5828276424299,-271542825434),
    (15,4,22,-6518324663509,241571718794),
    (18,2,22,-63850163320832,311005061120),
    (19,4,11,-10760455,-35619),
    (25,11,11,-34143901,1482984)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_281 : covered 281 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,6,8,1023,1204),
    (17,4,4,273,-4),
    (23,6,8,260241,-4340)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_283 : covered 283 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,30,-11814443,342280),
    (5,2,10,1969,102),
    (6,2,15,203776,-27520),
    (7,1,15,-1188287,76767),
    (9,1,15,-11814443,342280),
    (10,2,5,136,-12),
    (14,6,30,-63029559990845440,5978274406662144),
    (15,2,15,42752077,-27756709),
    (15,7,3,53,-1),
    (18,8,30,-2400943954521260032,-265017593039421440),
    (19,2,30,-13350119446853043355,-303806616971742744),
    (21,1,10,-4015615,-31306),
    (21,8,6,-8695,-134),
    (23,3,5,-657,103)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_285 : covered 285 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,2,4,-11,-2),
    (10,0,2,10,0),
    (14,2,4,-44,-8),
    (15,0,2,15,0),
    (17,5,4,-251,-6),
    (19,0,2,19,0),
    (21,9,4,-99,-18)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_287 : covered 287 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-51,-26),
    (7,0,2,7,0),
    (10,4,8,-816,416),
    (11,3,8,-13485,-238),
    (14,0,2,14,0),
    (17,2,4,285,-2),
    (22,8,8,-215760,3808),
    (23,1,4,45,22)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_291 : covered 291 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,1,4,73,-4),
    (13,4,8,23711,-660),
    (17,8,8,79633,1044),
    (19,8,8,-125471,-1460),
    (22,10,4,292,16),
    (23,4,8,209807,-7676)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_293 : covered 293 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,18,1891621,20088),
    (7,3,6,243,-10),
    (10,2,9,3968,-1296),
    (13,5,18,5356945773,-378064360),
    (14,4,3,20,-2),
    (17,3,9,-65491,13966),
    (23,9,18,-1679651616563,26864638470),
    (25,8,9,1891621,-20088)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_295 : covered 295 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-7,-10),
    (5,0,2,5,0),
    (6,2,10,-224,320),
    (9,2,5,-7,10),
    (10,0,2,10,0),
    (11,2,10,126949,4080),
    (15,5,5,625,-25),
    (18,2,10,1886432,4480),
    (22,2,10,4062368,130560),
    (23,10,10,4316407,196560)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_299 : covered 299 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,4,3,-2),
    (13,0,2,13,0),
    (14,2,4,12,-8),
    (23,0,2,23,0)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma small_indices : ∀ n : Fin 301, 1 < n.val → n.val % 2 = 1 →
    ¬9 ∣ n.val → ¬25 ∣ n.val → ¬49 ∣ n.val → ¬121 ∣ n.val →
    ¬169 ∣ n.val → ¬289 ∣ n.val → n.val ∈ [3,5,7,11,13,15,17,19,21,23,29,31,33,35,37,39,41,43,47,51,53,55,57,59,61,65,67,69,71,73,77,79,83,85,87,89,91,93,95,97,101,103,105,107,109,111,113,115,119,123,127,129,131,133,137,139,141,143,145,149,151,155,157,159,161,163,165,167,173,177,179,181,183,185,187,191,193,195,197,199,201,203,205,209,211,213,215,217,219,221,223,227,229,231,233,235,237,239,241,247,249,251,253,255,257,259,263,265,267,269,271,273,277,281,283,285,287,291,293,295,299] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma all_small {d : ℕ} (hd : 1 < d) (hu : d ≤ 300) (ho : d % 2 = 1)
    (hs : Squarefree d) : covered d := by
  have ns (a : ℕ) (ha : 1 < a) : ¬ a*a ∣ d := by
    intro h
    have := Nat.isUnit_iff.mp (hs a h)
    omega
  have ht : d ∈ [3,5,7,11,13,15,17,19,21,23,29,31,33,35,37,39,41,43,47,51,53,55,57,59,61,65,67,69,71,73,77,79,83,85,87,89,91,93,95,97,101,103,105,107,109,111,113,115,119,123,127,129,131,133,137,139,141,143,145,149,151,155,157,159,161,163,165,167,173,177,179,181,183,185,187,191,193,195,197,199,201,203,205,209,211,213,215,217,219,221,223,227,229,231,233,235,237,239,241,247,249,251,253,255,257,259,263,265,267,269,271,273,277,281,283,285,287,291,293,295,299] := small_indices ⟨d,by omega⟩ hd ho
    (ns 3 (by decide)) (ns 5 (by decide)) (ns 7 (by decide)) (ns 11 (by decide))
    (ns 13 (by decide)) (ns 17 (by decide))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table_3
  · exact table_5
  · exact table_7
  · exact table_11
  · exact table_13
  · exact table_15
  · exact table_17
  · exact table_19
  · exact table_21
  · exact table_23
  · exact table_29
  · exact table_31
  · exact table_33
  · exact table_35
  · exact table_37
  · exact table_39
  · exact table_41
  · exact table_43
  · exact table_47
  · exact table_51
  · exact table_53
  · exact table_55
  · exact table_57
  · exact table_59
  · exact table_61
  · exact table_65
  · exact table_67
  · exact table_69
  · exact table_71
  · exact table_73
  · exact table_77
  · exact table_79
  · exact table_83
  · exact table_85
  · exact table_87
  · exact table_89
  · exact table_91
  · exact table_93
  · exact table_95
  · exact table_97
  · exact table_101
  · exact table_103
  · exact table_105
  · exact table_107
  · exact table_109
  · exact table_111
  · exact table_113
  · exact table_115
  · exact table_119
  · exact table_123
  · exact table_127
  · exact table_129
  · exact table_131
  · exact table_133
  · exact table_137
  · exact table_139
  · exact table_141
  · exact table_143
  · exact table_145
  · exact table_149
  · exact table_151
  · exact table_155
  · exact table_157
  · exact table_159
  · exact table_161
  · exact table_163
  · exact table_165
  · exact table_167
  · exact table_173
  · exact table_177
  · exact table_179
  · exact table_181
  · exact table_183
  · exact table_185
  · exact table_187
  · exact table_191
  · exact table_193
  · exact table_195
  · exact table_197
  · exact table_199
  · exact table_201
  · exact table_203
  · exact table_205
  · exact table_209
  · exact table_211
  · exact table_213
  · exact table_215
  · exact table_217
  · exact table_219
  · exact table_221
  · exact table_223
  · exact table_227
  · exact table_229
  · exact table_231
  · exact table_233
  · exact table_235
  · exact table_237
  · exact table_239
  · exact table_241
  · exact table_247
  · exact table_249
  · exact table_251
  · exact table_253
  · exact table_255
  · exact table_257
  · exact table_259
  · exact table_263
  · exact table_265
  · exact table_267
  · exact table_269
  · exact table_271
  · exact table_273
  · exact table_277
  · exact table_281
  · exact table_283
  · exact table_285
  · exact table_287
  · exact table_291
  · exact table_293
  · exact table_295
  · exact table_299

section Residue
open Zsqrtd

def pow9 (d : ℕ) (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | m+1 =>
    let t := pow9 d x y m
    ((t.1*x + (-(2*(d:ℤ)))*t.2*y)%9,(t.1*y+t.2*x)%9)

lemma pow9_mod {d : ℕ} (η : Quad d) {x y : ℤ}
    (hx : x ≡ η.re [ZMOD 9]) (hy : y ≡ η.im [ZMOD 9]) (n : ℕ) :
    (pow9 d x y n).1 ≡ (η^n).re [ZMOD 9] ∧
    (pow9 d x y n).2 ≡ (η^n).im [ZMOD 9] := by
  induction n with
  | zero => simp [pow9]
  | succ n ih =>
    simp only [pow9,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    constructor
    · exact (Int.mod_modEq _ _).trans ((ih.1.mul hx).add
        ((ih.2.mul_left (-(2*(d:ℤ)))).mul hy))
    · exact (Int.mod_modEq _ _).trans ((ih.1.mul hy).add (ih.2.mul hx))

def witness (d c : ℕ) (b : ℤ) (e : ℕ) : Prop :=
  ∃ (C : ℕ) (B t x y : ℤ),
    ((C=c ∧ B=b) ∨ (B= -(b+c*t) ∧ (b+c*t)^2 + 2*(d:ℤ) = (c:ℤ)*C)) ∧
    C%2=1 ∧ (2:ℤ) ∣ x ∧ x*x+2*(d:ℤ)*y*y=2*(C:ℤ)^e ∧
    chain d C B e x (-y) = true ∧
    ∀ i j : Fin 9,
      let r := pow9 d i.val j.val e
      (x*r.1+ (-(2*(d:ℤ)))*(-y)*r.2)%9 ≠ (x*x+2*(d:ℤ)*y*y)%9

lemma no_witness {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ} {I : Ideal (Quad d)}
    (hd : 0 < d) (he : Odd e) (hi : represents I c b)
    (hp : (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (hw : witness d c b e) : False := by
  obtain ⟨C,B,t,x,y,hm,hC,hx,hN,hv,ht⟩ := hw
  have hodd : Odd C := Nat.odd_iff.mpr hC
  have hr : represents I C B := by
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
    · exact hi
    · exact swap_rep (shift_rep hi t) hodd.pos h
  have hj := verify_ram hodd hr hx hN hv hp
  obtain ⟨η,hη⟩ := real_identity hd he hr hp ha hj
  let i : Fin 9 := ⟨(η.re%9).toNat,by omega⟩
  let j : Fin 9 := ⟨(η.im%9).toNat,by omega⟩
  have hi' : (i.val:ℤ) ≡ η.re [ZMOD 9] := by
    rw [show (i.val:ℤ)=η.re%9 by dsimp [i];omega]
    exact Int.mod_modEq _ _
  have hj' : (j.val:ℤ) ≡ η.im [ZMOD 9] := by
    rw [show (j.val:ℤ)=η.im%9 by dsimp [j];omega]
    exact Int.mod_modEq _ _
  have h₉ := pow9_mod η hi' hj' e
  have hreal : x*(η^e).re + (-(2*(d:ℤ)))*(-y)*(η^e).im = x*x+2*(d:ℤ)*y*y := by
    rw [Zsqrtd.re_mul,Zsqrtd.star_mk,Zsqrtd.norm_def] at hη
    dsimp only at hη
    linarith only [hη]
  apply ht i j
  have hh := (h₉.1.mul_left x).add (h₉.2.mul_left ((-(2*(d:ℤ)))*(-y)))
  rw [hreal] at hh
  exact hh

end Residue

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_3_pos : witness 283 3 (1) 15 := by
  refine ⟨205,(-7),(2),-203556957098319942,(-9720496164437789),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_3_neg : witness 283 3 (-(1)) 15 := by
  refine ⟨205,(-(-7)),(-(2)),-203556957098319942,(-(-9720496164437789)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_14_pos : witness 283 14 (6) 15 := by
  refine ⟨43,(-6),(0),2520538514160,(-1346589877),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_14_neg : witness 283 14 (-(6)) 15 := by
  refine ⟨43,(-(-6)),(-(0)),2520538514160,(-(-1346589877)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_18_pos : witness 283 18 (8) 15 := by
  refine ⟨35,(-8),(0),391332464312,(15536748921),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_18_neg : witness 283 18 (-(8)) 15 := by
  refine ⟨35,(-(-8)),(-(0)),391332464312,(-(15536748921)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_19_pos : witness 283 19 (2) 15 := by
  refine ⟨19,(2),(0),1353147288,(-224518513),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_283_19_neg : witness 283 19 (-(2)) 15 := by
  refine ⟨19,(-(2)),(-(0)),1353147288,(-(-224518513)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_5_pos : witness 293 5 (2) 9 := by
  refine ⟨5,(2),(0),248,(-81),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_5_neg : witness 293 5 (-(2)) 9 := by
  refine ⟨5,(-(2)),(-(0)),248,(-(-81)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_13_pos : witness 293 13 (5) 9 := by
  refine ⟨13,(5),(0),72440,(5219),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_13_neg : witness 293 13 (-(5)) 9 := by
  refine ⟨13,(-(5)),(-(0)),72440,(-(5219)),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_23_pos : witness 293 23 (9) 9 := by
  refine ⟨23,(9),(0),348570,(77071),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_293_23_neg : witness 293 23 (-(9)) 9 := by
  refine ⟨23,(-(9)),(-(0)),348570,(-(77071)),?_⟩
  decide +kernel

lemma exception_of_gate {d c e n : ℕ} {b : ℤ}
    (he : e=9 ∨ e=15 ∨ e=25) (ho : 2*e ∣ n)
    (hg : gate d c b.natAbs n = true) :
    (d=181 ∧ e=9) ∨ witness d c b e := by
  unfold gate at hg
  obtain ⟨h₉,h₁₅,h₂₅⟩ := of_decide_eq_true hg
  rcases he with rfl|rfl|rfl
  · rcases h₉ ho with h|⟨rfl,h⟩
    · exact .inl ⟨h,rfl⟩
    right
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
      · exact ex_293_5_pos
      · exact ex_293_5_neg
    · rcases (show b=5 ∨ b= -5 by omega) with rfl|rfl
      · exact ex_293_13_pos
      · exact ex_293_13_neg
    · rcases (show b=9 ∨ b= -9 by omega) with rfl|rfl
      · exact ex_293_23_pos
      · exact ex_293_23_neg
  · obtain ⟨rfl,h⟩ := h₁₅ ho
    right
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
      · exact ex_283_3_pos
      · exact ex_283_3_neg
    · rcases (show b=6 ∨ b= -6 by omega) with rfl|rfl
      · exact ex_283_14_pos
      · exact ex_283_14_neg
    · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
      · exact ex_283_18_pos
      · exact ex_283_18_neg
    · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
      · exact ex_283_19_pos
      · exact ex_283_19_neg
  · exact (h₂₅ ho).elim

lemma reject181 (a u : ℕ) (h : 181*u^2+2=a^9) : False := by
  have hh : (a:ZMod 181)^9 = 2 := by
    have hv := congrArg (fun x : ℕ => (x:ZMod 181)) h.symm
    have hz : (181 : ZMod 181) = 0 := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using hv
  have ht : ∀ x : ZMod 181, x^9 ≠ 2 := by decide +kernel
  exact ht a hh

/-- Exclusion for a single base. The other point and both
primitivity assumptions in the original target are unnecessary. -/
theorem odd_small {d e a u : ℕ} (hd : d ≤ 300) (hsf : Squarefree d)
    (he : e=9 ∨ e=15 ∨ e=25) (ha : 2 < a) (hdo : d%2=1)
    (hA : a%8=(d+2)%8) (hs : d*u^2+2=a^e) : False := by
  have hpos : 0 < d := by omega
  have : IsDomain (Quad d) := neg_domain (by omega)
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨h1,g,hg,hk⟩ := full_order hpos ha hao he hs
  obtain ⟨hI,hn⟩ := initial_rep hao (by omega : 0 < e) hs
  obtain ⟨c,r,hc,hu,hr,hk',hm,hJ⟩ := reduce_small hpos hd hao.pos hI hn
  obtain ⟨n,x,y,hN,hc',ht⟩ := read_table (all_small h1 hd hdo hsf) hc hu hr hk' hm
  have hdiv : 2*e ∣ n := by
    rw [← hg]
    exact (hk n).mpr (verify_power hc hJ hN hc')
  rcases exception_of_gate he hdiv ht with ⟨hD,hE⟩|hw
  · rw [hD,hE] at hs
    exact reject181 a u hs
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  let P : Ideal (Quad d) := Ideal.span {2,α}
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (hao.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def]
    linarith only [h]
  have htr : α + star α = 4 := by ext <;> norm_num [α]
  have hnorm : α * star α = 2*(a:Quad d)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hP : P^2 = Ideal.span {2} := above_two hco.pow_left htr hnorm
  have hpi : P*I^e = Ideal.span {α} := by
    unfold I
    rw [odd_part hco htr hnorm e (by omega) le_rfl]
    exact strand hco.pow_left hnorm
  exact no_witness hpos (Nat.odd_iff.mpr (by omega : e%2=1)) hJ (u:=u) hP hpi hw

end OMA.SmallOddOrders

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1.H1 := by
  intro d e a b u v hd hsf he ha _ ho hA _ _ _ hs _
  exact (OMA.SmallOddOrders.odd_small hd hsf he ha ho hA hs).elim
