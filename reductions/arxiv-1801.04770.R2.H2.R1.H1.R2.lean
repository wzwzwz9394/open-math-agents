import OMAReductions.R_arxiv_1801_04770_R2_H2_R1
import Mathlib

/-!
# Orders of ideals from a single shifted power

For e = 9, 15, 25, if d u² + 2 = a^e and a>2 is odd then d>1
and the ideal (a,2+u√(-2d)) has order exactly 2e in the class group.
The proof works directly in the order, without a squarefree hypothesis.
Only the last assembly uses finite and unbounded uniqueness inputs.
-/

-- Credit: @Antimony67
-- Parent: @lettucrisp, https://github.com/lefttosolve2/open-math-agents/pull/88216
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195 (ideal and trace lemmas)

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R2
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

theorem class_multiple {d a e u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d) (ha : 2 < a) (ho : Odd a)
    (he : e=9 ∨ e=15 ∨ e=25) (hs : d*u^2+2=a^e) :
    1 < d ∧ 2*e ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) := by
  obtain ⟨h,g,hg,_⟩ := full_order hd ha ho he hs
  exact ⟨h,hg ▸ orderOf_dvd_natCard g⟩

end Order

/-- A finite family of discriminants with unbounded base. The one
allowed point satisfies 3^9 - 2 = 19681. The cardinality condition
is effective here since the order is maximal for odd squarefree d. -/
def H1 : Prop :=
  ∀ (d e a u : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))],
    1 < d → d ≤ 100000 → Squarefree d → Odd d → (e=9 ∨ e=15 ∨ e=25) →
    2*e ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) →
    2 < a → a%8 = (d+2)%8 → a.Coprime u → d*u^2+2 = a^e →
    d=19681 ∧ e=9 ∧ a=3 ∧ u=1

/-- The unbounded discriminants. In particular, a class group
of exponent dividing a proper divisor of 2e no longer occurs. -/
def H2 : Prop :=
  ∀ (d e a b u v : ℕ) [IsDomain (Zsqrtd (-(2*(d:ℤ))))],
    100000 < d → Squarefree d → Odd d → (e=9 ∨ e=15 ∨ e=25) →
    (∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g = 2*e) →
    2 < a → 2 < b → a ≠ b → a%8 = (d+2)%8 → b%8 = (d+2)%8 →
    a.Coprime u → b.Coprime v → d*u^2+2 = a^e → d*v^2+2 = b^e → False

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H2_R1.H1 := by
  intro finite large d e a b u v hsf he ha hb hd hA hB hca hcb hu hv
  haveI : IsDomain (Zsqrtd (-(2*(d:ℤ)))) := neg_domain (by omega)
  have hdo : Odd d := Nat.odd_iff.mpr hd
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨hd',g,hg,_⟩ := full_order hdo.pos ha hao he hu
  rcases le_or_gt d 100000 with h|h
  · have hc : 2*e ∣ Nat.card (ClassGroup (Zsqrtd (-(2*(d:ℤ))))) :=
      hg ▸ orderOf_dvd_natCard g
    obtain ⟨_,_,ha',_⟩ := finite d e a u hd' h hsf hdo he hc ha hA hca hu
    obtain ⟨_,_,hb',_⟩ := finite d e b v hd' h hsf hdo he hc hb hB hcb hv
    exact ha'.trans hb'.symm
  by_contra hne
  exact large d e a b u v h hsf hdo he ⟨g,hg⟩ ha hb hne hA hB hca hcb hu hv

end OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R2
