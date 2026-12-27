import OMAReductions.R_mo_262380_R2

-- Reduction mo-262380.R2.H1.R1 of step mo-262380.R2.H1
-- Credit: @MonMothma1ABY

/-!
# Multiplicity and ideal powers for the strict prefix

Let I be the ideal of integral polynomials vanishing at a binary point x.
Take the multiplicity after reduction modulo two. The second Hasse
derivatives of f and its derivative read off the quadratic and cubic terms.

A finite binary calculation first excludes lengths 2 through 32.
For larger lengths we prove the following necessary alternatives.

* Multiplicity at least four requires f and its derivative in I².
* At multiplicity three, f itself must lie in I³.
* An ordinary double root must lift simultaneously for f and its
  derivative to a zero in the ring of integral polynomials modulo I³.

The fourth power of a polynomial lifting a fourth root of x gives a
convenient base point. Applying the defect identity twice describes the
values there modulo I³. For the ordinary double root, the compatibility
equation supplies the same correction for both polynomials.

These are three open exclusions. None uses the defect operator or
requires finding a return time.
-/
namespace OMA.R_mo_262380_R2_H1_R1
open Polynomial Finset

def H1 : Prop :=
  ∀ (x : AlgebraicClosure (ZMod 2)) (m k : ℕ), Odd m → IsPrimitiveRoot x m →
    33 ≤ k → k+1 < m →
    let I := RingHom.ker (aeval (R:=ℤ) x).toRingHom
    let f : ℤ[X] := ∑ i ∈ range k, ∏ j ∈ Icc 1 i, X*(1+X^j)^2
    f ∈ I^2 → derivative f ∈ I^2 → hasseDeriv 2 f ∈ I →
      hasseDeriv 2 (derivative f) ∉ I

def H2 : Prop :=
  ∀ (x : AlgebraicClosure (ZMod 2)) (m k : ℕ), Odd m → IsPrimitiveRoot x m →
    33 ≤ k → k+1 < m →
    let I := RingHom.ker (aeval (R:=ℤ) x).toRingHom
    let f : ℤ[X] := ∑ i ∈ range k, ∏ j ∈ Icc 1 i, X*(1+X^j)^2
    f ∈ I^3 → hasseDeriv 2 (derivative f) ∈ I

def H3 : Prop :=
  ∀ (x : AlgebraicClosure (ZMod 2)) (m k : ℕ), Odd m → IsPrimitiveRoot x m →
    33 ≤ k → k+1 < m →
    let I := RingHom.ker (aeval (R:=ℤ) x).toRingHom
    let f : ℤ[X] := ∑ i ∈ range k, ∏ j ∈ Icc 1 i, X*(1+X^j)^2
    hasseDeriv 2 f ∉ I → ∀ y : ℤ[X], X-y ∈ I →
      f.comp y ∈ I^3 → (derivative f).comp y ∉ I^3

section
variable {K : Type*} [Field K] [CharP K 2]

-- A binary row stores the current product and its two parity sums.
-- The common power of x in the odd terms is kept outside the square.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
lemma finite_prefix {k : ℕ} {x : K} (hx : x≠0) (hk : 2≤k) (hu : k≤32) :
    let f : ℤ[X] := ∑ i ∈ range k, ∏ j ∈ Icc 1 i, X*(1+X^j)^2
    aeval x f=0 → aeval x (derivative f)=0 → False := by
  let term (i : ℕ) : ℤ[X] := ∏ j ∈ Icc 1 i, X*(1+X^j)^2
  let F (k : ℕ) := ∑ i ∈ range k, term i
  change aeval x (F k)=0 → aeval x (derivative (F k))=0 → False
  intro hf hg
  have term_moment (x : K) (i : ℕ) :
      x * aeval x (derivative (term i)) = (i:K)*aeval x (term i) := by
    induction i with
    | zero => simp [term]
    | succ i ih =>
      rw [show term (i+1)=term i*(X*(1+X^(i+1))^2) by
        simp only [term,prod_Icc_succ_top (show 1 ≤ i+1 by omega)]]
      have h2 (f : ℤ[X]) : aeval x (derivative (f^2)) = 0 := by
        rw [sq,derivative_mul,mul_comm f (derivative f),_root_.map_add,CharTwo.add_self_eq_zero]
      rw [derivative_mul,derivative_mul,derivative_X]
      simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_one,
        aeval_X,Nat.cast_succ,h2,mul_zero,add_zero]
      linear_combination x*(1+x^(i+1))^2*ih

  let bits (x : K) (a : ℕ) := ∑ i ∈ range a, if a.testBit i then x^i else 0

  have bits_eq (x : K) (a b : ℕ) (h : a ≤ b) : bits x a =
      ∑ i ∈ range b, if a.testBit i then x^i else 0 := by
    apply sum_subset (range_mono h)
    intro i _ hi
    simp only [mem_range,not_lt] at hi
    rw [Nat.testBit_eq_false_of_lt (hi.trans_lt i.lt_two_pow_self),if_neg (by decide)]

  have bits_add (x : K) (a b : ℕ) : bits x (a ^^^ b) = bits x a + bits x b := by
    let t := a+b+(a ^^^ b)
    rw [bits_eq x _ t (by unfold t;omega),bits_eq x a t (by unfold t;omega),
        bits_eq x b t (by unfold t;omega),←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

  have bits_one (x : K) : bits x 1=1 := by
    unfold bits; rw [sum_range_one,if_pos (by decide),pow_zero]

  have bits_shift (x : K) (a j : ℕ) : bits x (a <<< j)=x^j*bits x a := by
    induction j with
    | zero => simp
    | succ j ih =>
      let b := a <<< j
      have ht : a <<< (j+1) = Nat.bit false b := by
        rw [Nat.bit_false]
        unfold b
        rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_succ];ring
      rw [ht,pow_succ',mul_assoc,←ih]
      change bits x (Nat.bit false b) = x*bits x b
      rw [bits_eq _ _ (2*b+1) (by rw [Nat.bit_false];exact Nat.le_succ (2*b)),
        sum_range_succ',Nat.testBit_bit_zero,if_neg (by decide),add_zero,
        bits_eq x b (2*b) (by omega),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.testBit_bit_succ]
      cases b.testBit i <;> simp [pow_succ']

  let row := Nat.rec (motive:=fun _ => ℕ × ℕ × ℕ) (1,1,0)
    (fun n s =>
      let v := s.1 ^^^ (s.1 <<< (n+1))
      if n%2=0 then (v,s.2.1,s.2.2 ^^^ v)
      else (v <<< 1,s.2.1 ^^^ (v <<< 1),s.2.2))
  let check := Nat.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun a b => a==1 || b==1)
    (fun _ recf a b => if a==1 || b==1 then true else
      if a < b then recf a (b ^^^ (a <<< (b.log2-a.log2)))
      else recf b (a ^^^ (b <<< (a.log2-b.log2))))
  have ok {i a b : ℕ} (hc : check i a b=true)
      (ha : bits x a=0) (hb : bits x b=0) : False := by
    have done (a b : ℕ) (e : (a==1 || b==1)=true) (pa : bits x a=0) (pb : bits x b=0) : False := by
      simp only [Bool.or_eq_true,beq_iff_eq] at e
      rcases e with rfl|rfl
      · exact one_ne_zero ((bits_one x).symm.trans pa)
      · exact one_ne_zero ((bits_one x).symm.trans pb)
    induction i generalizing a b with
    | zero => exact done a b hc ha hb
    | succ i ih =>
      change (if a==1 || b==1 then true else
        if a < b then check i a (b ^^^ (a <<< (b.log2-a.log2)))
        else check i b (a ^^^ (b <<< (a.log2-b.log2))))=true at hc
      split at hc
      · exact done a b (by assumption) ha hb
      split at hc
      · exact ih hc ha (by rw [bits_add,bits_shift,ha,hb,mul_zero,zero_add])
      · exact ih hc hb (by rw [bits_add,bits_shift,ha,hb,mul_zero,zero_add])
  have step (i : ℕ) : row (i+1) =
      let s := row i
      let v := s.1 ^^^ (s.1 <<< (i+1))
      if i%2=0 then (v,s.2.1,s.2.2 ^^^ v)
      else (v <<< 1,s.2.1 ^^^ (v <<< 1),s.2.2) := rfl
  have invariant (i : ℕ) :
      aeval x (term i)=x^(i%2)*(bits x (row i).1)^2 ∧
      aeval x (F (i+1))=(bits x (row i).2.1)^2+x*(bits x (row i).2.2)^2 ∧
      x*aeval x (derivative (F (i+1)))=x*(bits x (row i).2.2)^2 := by
    induction i with
    | zero =>
      have h0 : row 0=(1,1,0) := rfl
      have h00 : bits x 0=0 := by simp [bits]
      simp [F,term,h0,bits_one,h00]
    | succ i ih =>
      have hnext : aeval x (term (i+1))=x^(i%2)*(bits x (row i).1)^2*(x*(1+x^(i+1))^2) := by
        rw [show term (i+1)=term i*(X*(1+X^(i+1))^2) by
          simp only [term,prod_Icc_succ_top (show 1 ≤ i+1 by omega)]]
        rw [_root_.map_mul,ih.1];simp
      have hi : (↑(i+1:ℕ):K) = ↑((i+1)%2:ℕ) := by
        have he := congrArg (fun j : ℕ => (j:K)) (Nat.mod_add_div (i+1) 2)
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),
          zero_mul,add_zero] using he.symm
      rw [show F (i+1+1)=F (i+1)+term (i+1) from sum_range_succ term _,
        _root_.map_add,ih.2.1,_root_.map_add,_root_.map_add,mul_add,ih.2.2,term_moment,hi,hnext,step]
      by_cases he : i%2=0
      · simp only [if_pos he]
        simp only [he,show (i+1)%2=1 by omega,Nat.cast_one,pow_one,pow_zero,one_mul,
          bits_add,bits_shift,CharTwo.add_sq]
        refine ⟨?_,?_,?_⟩ <;> first | rfl | trivial | ring1
      · simp only [if_neg he]
        simp only [show i%2=1 by omega,show (i+1)%2=0 by omega,Nat.cast_zero,
          pow_one,pow_zero,zero_mul,one_mul,add_zero,bits_add,bits_shift,mul_pow,CharTwo.add_sq]
        refine ⟨?_,?_,?_⟩ <;> first | rfl | trivial | ring1
  have cert : ∀ n : Fin 31, check ((n.val+2)^2) (row (n.val+1)).2.1 (row (n.val+1)).2.2=true := by
    unfold check row
    decide +kernel
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k=n+2 := ⟨k-2,by omega⟩
  obtain ⟨_,he,ho⟩ := invariant (n+1)
  rw [hg,mul_zero] at ho
  rw [hf,←ho,add_zero] at he
  exact ok (i:=(n+2)^2) (a:=(row (n+1)).2.1) (b:=(row (n+1)).2.2)
    (cert ⟨n,by omega⟩) ((pow_eq_zero_iff (by decide : 2≠0)).mp he.symm)
    ((pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp ho.symm).resolve_left hx))


end
section
variable {K : Type*} [Field K]

lemma double_der (a : ℤ[X]) : 2*hasseDeriv 2 a = derivative (derivative a) := by
  have h := congrFun (factorial_smul_hasseDeriv (R:=ℤ) 2) a
  change (2:ℕ) • hasseDeriv 2 a = derivative (derivative a) at h
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using h

lemma hasse_mul_x (a : ℤ[X]) :
    hasseDeriv 2 (a*X) = hasseDeriv 2 a*X + derivative a := by
  apply mul_left_cancel₀ (show (2:ℤ[X]) ≠ 0 by norm_num)
  rw [double_der,derivative_mul,derivative_X,mul_one,_root_.map_add,derivative_mul,
    derivative_X,←double_der]
  ring

lemma eval_hasse (x : K) (a : ℤ[X]) : aeval x (hasseDeriv 2 a)=
    (taylor x (a.map (Int.castRingHom K))).coeff 2 := by
  have hh : hasseDeriv 2 (a.map (Int.castRingHom K)) =
      (hasseDeriv 2 a).map (Int.castRingHom K) := by
    ext n
    rw [hasseDeriv_coeff,coeff_map,coeff_map,hasseDeriv_coeff,_root_.map_mul,_root_.map_natCast]
  rw [taylor_coeff,hh]
  exact (eval_map_algebraMap _ _).symm

lemma translate3 (P t h : ℤ[X]) :
    ∃ H : ℤ[X], P.comp (t+h) = P.comp t + h*(derivative P).comp t +
      h^2*(hasseDeriv 2 P).comp t + h^3*H := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    rw [C_comp,C_comp,derivative_C,hasseDeriv_C 2 a (by decide),zero_comp]
    ring
  | add a b ha hb =>
    obtain ⟨A,ha⟩ := ha
    obtain ⟨B,hb⟩ := hb
    refine ⟨A+B,?_⟩
    rw [add_comp,ha,hb,_root_.map_add,_root_.map_add,add_comp,add_comp,add_comp]
    ring
  | monomial n a ih =>
    obtain ⟨H,hH⟩ := ih
    let p := C a * X^n
    refine ⟨(t+h)*H + (hasseDeriv 2 p).comp t,?_⟩
    rw [pow_succ,←mul_assoc,mul_comp,X_comp,derivative_mul,derivative_X,hasse_mul_x,hH]
    simp only [p,add_comp,mul_comp,one_comp,X_comp]
    ring

lemma at_comp (x : K) (a b : ℤ[X]) : aeval x (a.comp b)=aeval (aeval x b) a := by
  exact aeval_comp x

variable [CharP K 2]

lemma frob4 {x : K} {z : ℤ[X]} (hz : aeval x (z^4)=x) (a : ℤ[X]) :
    (aeval x (a.comp z))^4=aeval x a := by
  rw [_root_.map_pow] at hz
  rw [at_comp]
  have he : (iterateFrobenius K 2 2).comp (aeval (R:=ℤ) (aeval x z)).toRingHom =
      (aeval (R:=ℤ) x).toRingHom := by
    ext <;> simp [RingHom.comp_apply,iterateFrobenius_def,show (2:ℕ)^2=4 by decide,hz]
  exact DFunLike.congr_fun he a

lemma mul2 {I : Ideal ℤ[X]} {a b : ℤ[X]} (ha : a∈I) (hb : b∈I) :
    a*b∈I^2 := by
  rw [sq];exact Ideal.mul_mem_mul ha hb

lemma mul3 {I : Ideal ℤ[X]} {a b : ℤ[X]} (ha : a∈I^2) (hb : b∈I) :
    a*b∈I^3 := by
  rw [pow_succ];exact Ideal.mul_mem_mul ha hb

lemma expansion4 (D : ℤ[X] → ℤ[X]) (spec : ∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a)
    (a z : ℤ[X]) :
    a.comp (z^4) = ((a.comp z)^2-2*(D a).comp z)^2 -
      2*((D a).comp z)^2 + 4*(D (D a)).comp z := by
  have h (b y : ℤ[X]) : b.comp (y^2)=(b.comp y)^2-2*(D b).comp y := by
    have he := congrArg (fun A : ℤ[X] => A.comp y) (spec b)
    simpa only [comp_assoc,pow_comp,X_comp,sub_comp,mul_comp,ofNat_comp,Nat.cast_ofNat] using he
  rw [show z^4=(z^2)^2 by ring,h a (z^2),h a z,h (D a) z]
  ring

set_option maxHeartbeats 600000 in
lemma lifting (D : ℤ[X] → ℤ[X]) (spec : ∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a)
    {x : K} {z a : ℤ[X]} (hz : aeval x (z^4)=x) (ha : aeval x a=0)
    (hb : aeval x (D a)=0) (I : Ideal ℤ[X]) (hi : ∀ b, b∈I ↔ aeval x b=0) :
    a.comp (z^4)-4*(D (D a)).comp z ∈ I^3 := by
  have h1 : (2:ℤ[X])∈I := (hi _).mpr (by rw [_root_.map_ofNat,CharTwo.two_eq_zero (R:=K)])
  have h2 : a.comp z∈I := (hi _).mpr
    ((pow_eq_zero_iff (by decide : 4≠0)).mp ((frob4 hz _).trans ha))
  have h3 : (D a).comp z∈I := (hi _).mpr
    ((pow_eq_zero_iff (by decide : 4≠0)).mp ((frob4 hz _).trans hb))
  have hq := mul2 (I:=I) h2 h2
  rw [←sq] at hq
  have h4 := (I^2).sub_mem hq (mul2 (I:=I) h1 h3)
  have h5 := (show I^2 ≤ I from Ideal.pow_le_self (by decide : 2≠0)) h4
  rw [expansion4 D spec,add_sub_cancel_right,sq (_-_),sq ((D a).comp z),mul_comm 2 (_*_)]
  exact (I^3).sub_mem (mul3 (I:=I) h4 h5) (mul3 (I:=I) (mul2 (I:=I) h3 h3) h1)



lemma square_in {I : Ideal ℤ[X]} {a : ℤ[X]} (h : a∈I) : a^2∈I^2 := by
  rw [sq a];exact mul2 (I:=I) h h
lemma cube_in {I : Ideal ℤ[X]} {a : ℤ[X]} (h : a∈I) : a^3∈I^3 := by
  rw [pow_succ a 2];exact mul3 (I:=I) (square_in h) h
lemma forget3 {I : Ideal ℤ[X]} {a : ℤ[X]} (h : a∈I^3) : a∈I^2 := by
  have hl : I^3 ≤ I^2 := by
    rw [pow_succ I 2]
    exact Ideal.mul_le.mpr (fun _ ha b _ => (I^2).mul_mem_right b ha)
  exact hl h
lemma two_sq {I : Ideal ℤ[X]} (h : (2:ℤ[X])∈I) : (4:ℤ[X])∈I^2 := by
  rw [show (4:ℤ[X])=2^2 by norm_num]
  exact square_in h

lemma forget_four {I : Ideal ℤ[X]} {a b : ℤ[X]} (h : (2:ℤ[X])∈I)
    (ha : a-4*b∈I^3) : a∈I^2 := by
  have he := (I^2).add_mem (forget3 (I:=I) ha) ((I^2).mul_mem_right b (two_sq h))
  rwa [sub_add_cancel] at he

lemma back2 {I : Ideal ℤ[X]} {a t : ℤ[X]} (ht : X-t∈I)
    (ha : a.comp t∈I^2) (hb : (derivative a).comp t∈I) : a∈I^2 := by
  obtain ⟨q,h⟩ := translate3 a t (X-t)
  rw [show t+(X-t)=X by ring,comp_X] at h
  rw [h]
  apply (I^2).add_mem
  · apply (I^2).add_mem
    · exact (I^2).add_mem ha (mul2 (I:=I) ht hb)
    · exact (I^2).mul_mem_right _ (square_in ht)
  · exact (I^2).mul_mem_right _ (forget3 (I:=I) (cube_in ht))

lemma back3 {I : Ideal ℤ[X]} {a t A : ℤ[X]} (ht : X-t∈I)
    (h2 : (2:ℤ[X])∈I) (ha : a.comp t-4*A∈I^3) (hA : A∈I)
    (hb : (derivative a).comp t∈I^2) (hc : (hasseDeriv 2 a).comp t∈I) : a∈I^3 := by
  obtain ⟨q,h⟩ := translate3 a t (X-t)
  rw [show t+(X-t)=X by ring,comp_X] at h
  rw [h]
  have ha' := (I^3).add_mem ha (mul3 (I:=I) (two_sq h2) hA)
  rw [sub_add_cancel] at ha'
  apply (I^3).add_mem
  · apply (I^3).add_mem
    · rw [mul_comm (X-t)]
      exact (I^3).add_mem ha' (mul3 (I:=I) hb ht)
    · exact mul3 (I:=I) (square_in ht) hc
  · exact (I^3).mul_mem_right _ (cube_in ht)

lemma forward3 {I : Ideal ℤ[X]} {a t A B : ℤ[X]} (h2 : (2:ℤ[X])∈I)
    (ha : a.comp t-4*A∈I^3) (hb : (derivative a).comp t-2*B∈I^2) (W : ℤ[X])
    (hw : A+W*B+W^2*(hasseDeriv 2 a).comp t∈I) :
    a.comp (t+2*W)∈I^3 := by
  obtain ⟨q,hq⟩ := translate3 a t (2*W)
  have hh := I.mul_mem_right W h2
  have h := (I^3).add_mem ((I^3).add_mem
    ((I^3).add_mem ha (mul3 (I:=I) hb hh)) (mul3 (I:=I) (two_sq h2) hw))
    ((I^3).mul_mem_right q (cube_in hh))
  rw [hq]
  convert h using 1
  ring

end
section
variable {K : Type*} [Field K]
lemma at_same {x : K} {t : ℤ[X]} (ht : aeval x t=x) (a : ℤ[X]) :
    aeval x (a.comp t)=aeval x a := by rw [at_comp,ht]


lemma preimage_root {x : (AlgebraicClosure (ZMod 2))} {d : ℕ} (hd : 0<d) (h : x^(2^d)=x) (A : ℤ[X]) (j : ℕ) :
    ∃ W : ℤ[X], (aeval x W)^(2^j) = aeval x A := by
  have hh : (aeval x A)^(2^d) = aeval x A := by
    have he : (iterateFrobenius (AlgebraicClosure (ZMod 2)) 2 d).comp (aeval (R:=ℤ) x).toRingHom = (aeval (R:=ℤ) x).toRingHom := by
      ext <;> simp [iterateFrobenius_def,h,RingHom.comp_apply]
    exact DFunLike.congr_fun he A
  induction j with
  | zero => exact ⟨A,by simp⟩
  | succ j ih =>
    obtain ⟨W,hw⟩ := ih
    refine ⟨W^(2^(d-1)),?_⟩
    rw [_root_.map_pow,pow_succ',←pow_mul,←mul_assoc,←pow_succ,
      Nat.sub_add_cancel hd,mul_comm (2^d),pow_mul,hw,hh]

theorem period {x : AlgebraicClosure (ZMod 2)} (hx : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ x^m = 1 := by
  let S := IntermediateField.adjoin (ZMod 2) ({x} : Set (AlgebraicClosure (ZMod 2)))
  have : FiniteDimensional (ZMod 2) S := IntermediateField.finiteDimensional_adjoin
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  have : Finite S := Module.finite_of_finite (ZMod 2)
  let y : S := ⟨x,IntermediateField.subset_adjoin (ZMod 2) {x} (by simp)⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite (Units.mk0 y hy)).exists_pow_eq_one
  have hu : y^n = 1 := by
    simpa using congrArg Units.val he
  refine ⟨n,hn,?_⟩
  simpa [y] using congrArg S.val hu


lemma ratio_root {x : (AlgebraicClosure (ZMod 2))} {d : ℕ} (hd : 0<d) (h : x^(2^d)=x) (A B : ℤ[X])
    (hn : aeval x B≠0) (j : ℕ) : ∃ W : ℤ[X], (aeval x W)^(2^j) = aeval x A / aeval x B := by
  obtain ⟨n,hn',he⟩ := period hn
  obtain ⟨W,hw⟩ := preimage_root hd h (A*B^(n-1)) j
  refine ⟨W,?_⟩
  rw [hw,_root_.map_mul,_root_.map_pow,eq_div_iff hn,mul_assoc,←pow_succ,Nat.sub_add_cancel hn',
    he,mul_one]

lemma char_zero4 (a b f g : (AlgebraicClosure (ZMod 2)))
    (ha : a≠0)
    (he : (g*a^4-f*b^4)^2=f*a^12) :
    let w := (g*a^4-f*b^4)/a^8
    f = w^2*a^4 ∧ g=w*a^4+w^2*b^4 := by
  intro w
  have hw : w*a^8=g*a^4-f*b^4 := div_mul_cancel₀ _ (pow_ne_zero _ ha)
  have h : f=w^2*a^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 12 ha)
    rw [←he,←hw]
    ring
  refine ⟨h,?_⟩
  rw [h] at hw
  apply mul_right_cancel₀ (pow_ne_zero 4 ha)
  linear_combination -hw


set_option maxHeartbeats 1200000 in
lemma classify {x : AlgebraicClosure (ZMod 2)} {f z : ℤ[X]} (hz : aeval x (z^4)=x)
    {d : ℕ} (hd : 0<d) (h : x^(2^d)=x)
    (D : ℤ[X] → ℤ[X]) (spec : ∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a)
    (I : Ideal ℤ[X]) (hi : ∀ a, a∈I ↔ aeval x a=0)
    (hf : aeval x f = 0) (hg : aeval x (derivative f) = 0)
    (hef : aeval x (D f)=0) (heg : aeval x (D (derivative f))=0)
    (he : (aeval x (D (D (derivative f))) * aeval x (hasseDeriv 2 f)^4 -
      aeval x (D (D f))*aeval x (hasseDeriv 2 (derivative f))^4)^2 =
        aeval x (D (D f))*aeval x (hasseDeriv 2 f)^12) :
    (f∈I^2 ∧ derivative f∈I^2 ∧ hasseDeriv 2 f∈I ∧ hasseDeriv 2 (derivative f)∈I) ∨
    (f∈I^3 ∧ hasseDeriv 2 (derivative f)∉I) ∨
    (hasseDeriv 2 f∉I ∧ ∃ y : ℤ[X], X-y∈I ∧ f.comp y∈I^3 ∧ (derivative f).comp y∈I^3) := by
  let g := derivative f
  let A := (D (D f)).comp z
  let B := (D (D g)).comp z
  let t := z^4
  let L := hasseDeriv 2 f
  let M := hasseDeriv 2 g
  have h2 : (2:ℤ[X])∈I := (hi _).mpr (by rw [_root_.map_ofNat,CharTwo.two_eq_zero (R:=AlgebraicClosure (ZMod 2))])
  have ht : X-t∈I := (hi _).mpr (by rw [_root_.map_sub,aeval_X,show aeval x t=x from hz,sub_self])
  have hA : f.comp t-4*A∈I^3 := lifting D spec hz hf hef I hi
  have hB : g.comp t-4*B∈I^3 := lifting D spec hz hg heg I hi
  have hft := forget_four (I:=I) h2 hA
  have hgt := forget_four (I:=I) h2 hB
  have ha : (aeval x A)^4=aeval x (D (D f)) := frob4 hz _
  have hb : (aeval x B)^4=aeval x (D (D g)) := frob4 hz _
  change (aeval x (D (D g))*aeval x L^4-aeval x (D (D f))*aeval x M^4)^2 =
      aeval x (D (D f))*aeval x L^12 at he
  by_cases hL : aeval x L=0
  · by_cases hM : aeval x M=0
    · left
      refine ⟨back2 (I:=I) ht hft ((hi _).mpr ((at_same (show aeval x t=x from hz) _).trans hg)),
        back2 (I:=I) ht hgt ?_,(hi _).mpr hL,(hi _).mpr hM⟩
      have htwo : (2:ℤ[X]).comp t=2 := by simp
      rw [←double_der,mul_comp,htwo]
      exact I.mul_mem_right _ h2
    · have hff : aeval x (D (D f))=0 := by simpa [hL,hM] using he
      have hAz := (pow_eq_zero_iff (by decide : 4≠0)).mp (ha.trans hff)
      exact Or.inr (Or.inl ⟨back3 (I:=I) ht h2 hA ((hi _).mpr hAz) hgt
        ((hi _).mpr ((at_same (show aeval x t=x from hz) _).trans hL)),(hi _).not.mpr hM⟩)
  right
  right
  obtain ⟨W,hw⟩ := ratio_root hd h
    (D (D g)*L^4 - D (D f)*M^4) (L^8)
    (by rw [_root_.map_pow];exact pow_ne_zero _ hL) 2
  simp only [_root_.map_sub,_root_.map_mul,_root_.map_pow,show (2:ℕ)^2=4 by decide] at hw
  obtain ⟨h1,h3⟩ := char_zero4 _ _ _ _ hL he
  rw [←hw,←ha] at h1
  rw [←hw,←hb] at h3
  have hz1 : aeval x A + aeval x W^2*aeval x L=0 := by
    apply (pow_eq_zero_iff (by decide : 4≠0)).mp
    simp only [show (4:ℕ)=2^2 by decide,add_pow_char_pow,mul_pow]
    rw [show (2:ℕ)^2=4 by decide,show (aeval x W^2)^4=(aeval x W^4)^2 by ring,h1,CharTwo.add_self_eq_zero]
  have hz2 : aeval x B+aeval x W*aeval x L+aeval x W^2*aeval x M=0 := by
    rw [add_assoc]
    apply (pow_eq_zero_iff (by decide : 4≠0)).mp
    simp only [show (4:ℕ)=2^2 by decide,add_pow_char_pow,mul_pow]
    rw [show (2:ℕ)^2=4 by decide,show (aeval x W^2)^4=(aeval x W^4)^2 by ring,h3,CharTwo.add_self_eq_zero]
  refine ⟨(hi _).not.mpr hL,t+2*W,?_,forward3 (I:=I) (B:=0) h2 hA ?_ W ?_,
    forward3 (I:=I) (B:=L.comp t) h2 hB ?_ W ?_⟩
  · rw [←sub_sub]
    exact I.sub_mem ht (I.mul_mem_right W h2)
  · rw [mul_zero,sub_zero];exact hgt
  · rw [hi,mul_zero,add_zero,_root_.map_add,_root_.map_mul,_root_.map_pow]
    erw [←at_same hz L] at hz1
    exact hz1
  · rw [←double_der,mul_comp,show (2:ℤ[X]).comp t=2 by simp]
    unfold L
    rw [sub_self]
    exact (I^2).zero_mem
  · rw [hi,_root_.map_add,_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_pow]
    erw [←at_same hz L,←at_same hz M] at hz2
    exact hz2

end

theorem main : H1 → H2 → H3 → OMA.R_mo_262380_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_mo_262380_R2.H1
  intro K Q x m k hm hx hk hl _ hd D spec h
  obtain ⟨d,hd,_,hr⟩ := hd
  let f : ℤ[X] := ∑ i ∈ range k, ∏ j ∈ Icc 1 i, X*(1+X^j)^2
  let I := RingHom.ker (aeval (R:=ℤ) x).toRingHom
  have hi (a : ℤ[X]) : a ∈ I ↔ aeval x a=0 := Iff.rfl
  obtain ⟨hf,hg,ef,eg,he⟩ := h
  have hk' : 33≤k := by
    by_contra! hh
    exact finite_prefix (hx.ne_zero (by omega)) hk (by omega) hf hg
  let z : ℤ[X] := X^(2^(d+d-2))
  have hz : aeval x (z^4)=x := by
    unfold z
    rw [_root_.map_pow,_root_.map_pow,aeval_X,←pow_mul,show (4:ℕ)=2^2 by decide,
      ←pow_add,Nat.sub_add_cancel (by omega : 2≤d+d),pow_add,pow_mul,hr,hr]
  have ht := classify (f:=f) hz hd hr D spec I hi hf hg ef eg
  have hs : (aeval x (D (D (derivative f))) * aeval x (hasseDeriv 2 f)^4 -
      aeval x (D (D f))*aeval x (hasseDeriv 2 (derivative f))^4)^2 =
        aeval x (D (D f))*aeval x (hasseDeriv 2 f)^12 := by
    erw [eval_hasse x f,eval_hasse x (derivative f)]
    exact he
  rcases ht hs with ⟨a,b,c,e⟩|⟨a,b⟩|⟨a,y,b,c,e⟩
  · exact h1 x m k hm hx hk' hl a b c e
  · exact b (h2 x m k hm hx hk' hl a)
  · exact h3 x m k hm hx hk' hl a y b c e

end OMA.R_mo_262380_R2_H1_R1

