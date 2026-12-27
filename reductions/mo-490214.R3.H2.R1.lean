import OMAReductions.R_mo_490214_R3
import Mathlib

/-!
Credit: @Qwert-ly

Even Faulhaber quotients descend along X(X+1). For each small irreducible
factor we test one complex point. A second derivative comparison controls
all later Bernoulli polynomials at that point.
-/

open Polynomial
open OMA.S_mo_490214 (faulhaber)

namespace OMA.R_mo_490214_R3_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 5 < a → a < b → a % 2 = 0 →
    ∀ P Q : ℚ[X],
      faulhaber (2 * a) = faulhaber 2 * P.comp (X * (X + 1)) →
      faulhaber (2 * b) = faulhaber 2 * Q.comp (X * (X + 1)) →
      IsCoprime P Q

def H2 : Prop :=
  ∀ a b : ℕ, 5 < a → a < b → a % 2 = 1 →
    ∀ P Q : ℚ[X],
      faulhaber (2 * a) = faulhaber 2 * P.comp (X * (X + 1)) →
      faulhaber (2 * b) = faulhaber 2 * Q.comp (X * (X + 1)) →
      IsCoprime P Q

section Helpers

private noncomputable def U : ℚ[X] := X * (X + 1)

private lemma formula (n : ℕ) (p : ℚ[X]) (h : p.eval 0 = 0)
    (d : ∀ x : ℚ, p.eval (x + 1) = p.eval x + (x + 1)^n) :
    faulhaber n = p := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨i, rfl⟩
  change (faulhaber n).eval (i : ℚ) = p.eval (i : ℚ)
  induction i with
  | zero => simp [faulhaber, eval_comp, h]
  | succ i ih =>
    rw [Nat.cast_succ, d, ← ih]
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    rw [add_comm ((i : ℚ) + 1) 1, bernoulli_eval_one_add, Nat.add_sub_cancel]
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    <;> ring

private lemma two : faulhaber 2 = C (1/6) * (2*X+1) * U := by
  apply formula
  · norm_num [U]
  · intro x
    norm_num [U] <;> ring

private noncomputable def p2 : ℚ[X] := 3*X-1
private noncomputable def p3 : ℚ[X] := 3*X^2-3*X+1
private noncomputable def p4 : ℚ[X] := 5*X^3-10*X^2+9*X-3
private noncomputable def p5 : ℚ[X] := 3*X^3-7*X^2+10*X-5
private noncomputable def lin : ℚ[X] := X-1

private lemma row2 : faulhaber 4 = faulhaber 2 * (C (1/5) * p2).comp U := by
  rw [two]
  apply formula
  · norm_num [U, eval_comp]
  · intro x
    norm_num [eval_comp, U, p2]
    <;> ring

private lemma row3 : faulhaber 6 = faulhaber 2 * (C (1/7) * p3).comp U := by
  rw [two]
  apply formula
  · norm_num [U, eval_comp]
  · intro x
    norm_num [eval_comp, U, p3]
    <;> ring

private lemma row4 : faulhaber 8 = faulhaber 2 * (C (1/15) * p4).comp U := by
  rw [two]
  apply formula
  · norm_num [U, eval_comp]
  · intro x
    norm_num [eval_comp, U, p4]
    <;> ring

private lemma row5 : faulhaber 10 = faulhaber 2 * (C (1/11) * (lin * p5)).comp U := by
  rw [two]
  apply formula
  · norm_num [U, eval_comp]
  · intro x
    norm_num [eval_comp, U, p5, lin]
    <;> ring

private lemma vanish (k : ℕ) (hk : 0 < k) :
    (Polynomial.bernoulli (2*k+1)).eval 1 = 0 := by
  rw [bernoulli_eval_one, bernoulli'_eq_zero_of_odd (Nat.odd_iff.mpr (by omega)) (by omega)]

private lemma reflect (k : ℕ) :
    (Polynomial.bernoulli (2*k+1)).comp (1-X) = -Polynomial.bernoulli (2*k+1) := by
  rw [bernoulli_comp_one_sub_X, (show Odd (2*k+1) from Nat.odd_iff.mpr (by omega)).neg_one_pow,
    neg_one_mul]

private lemma anti (k : ℕ) (hk : 0 < k) :
    (faulhaber (2*k)).comp (-1-X) = -faulhaber (2*k) := by
  have e := congrArg (fun p : ℚ[X] => p.comp (X+1)) (reflect k)
  simp only [comp_assoc, sub_comp, one_comp, X_comp, neg_comp] at e
  rw [show (1-(X+1) : ℚ[X]) = -X by ring] at e
  simp only [faulhaber, vanish k hk, map_zero, sub_zero, mul_comp, C_comp, comp_assoc,
    add_comp, X_comp, one_comp, show (-1-X+1 : ℚ[X]) = -X by ring, e, mul_neg]

private lemma splitPoly (p : ℚ[X]) :
    ∃ A B : ℚ[X], p = A.comp U + X * B.comp U := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q ih jh =>
    obtain ⟨A,B,rfl⟩ := ih
    obtain ⟨D,E,rfl⟩ := jh
    exact ⟨A+D,B+E,by rw [add_comp, add_comp]; ring⟩
  | monomial n a ih =>
    obtain ⟨A,B,h⟩ := ih
    refine ⟨X*B,A-B,?_⟩
    rw [pow_succ, ← mul_assoc, h, mul_comp, X_comp, sub_comp]
    unfold U
    ring

private lemma factor (k : ℕ) (hk : 1 < k) :
    ∃ P : ℚ[X], faulhaber (2*k) = faulhaber 2 * P.comp U := by
  obtain ⟨S,hS⟩ := associated_gcd_left_iff.mp
    (OMA.R_mo_490214_R3.h1_proof (2*k) (by omega) (by omega)).symm
  have hn : faulhaber 2 ≠ 0 := by
    intro e
    have t := congrArg (Polynomial.eval (1 : ℚ)) e
    norm_num [two, U] at t
  have h := anti k (by omega)
  rw [hS, mul_comp, show (faulhaber 2).comp (-1-X) = -faulhaber 2 from anti 1 (by decide),
    neg_mul, neg_inj] at h
  have hs := mul_left_cancel₀ hn h
  obtain ⟨A,B,e⟩ := splitPoly S
  have u : U.comp (-1-X) = U := by
    simp only [U, mul_comp, X_comp, add_comp, one_comp]
    ring
  simp only [e, add_comp, comp_assoc, mul_comp, X_comp, u] at hs
  have z : (2*X+1) * B.comp U = 0 := by linear_combination -hs
  have nz : (2*X+1 : ℚ[X]) ≠ 0 := by
    intro t
    have v := congrArg (Polynomial.eval (0 : ℚ)) t
    norm_num at v
  exact ⟨A, by rw [hS, e, (mul_eq_zero.mp z).resolve_left nz, mul_zero, add_zero]⟩

private lemma smallIrred (p : ℚ[X]) (d : 2 ≤ p.natDegree ∧ p.natDegree ≤ 3)
    (h : ∀ r : ℚ, p.eval r ≠ 0) : Irreducible p :=
  (irreducible_iff_roots_eq_zero_of_degree_le_three d.1 d.2).mpr
    (Multiset.eq_zero_of_forall_notMem fun r hr => h r (isRoot_of_mem_roots hr))

private lemma irr3 : Irreducible p3 := by
  have d : p3.natDegree = 2 := by unfold p3; compute_degree!
  apply smallIrred p3 (by omega)
  intro r h
  norm_num [p3] at h
  nlinarith [sq_nonneg (2*r-1)]

private lemma parity (r : ℚ) (h : (r.num : ZMod 2) = 0 ∧ (r.den : ZMod 2) = 0) : False := by
  have a : 2 ∣ r.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h.1)
  have b := (ZMod.natCast_eq_zero_iff _ 2).mp h.2
  have t := Nat.dvd_gcd a b
  rw [show Nat.gcd r.num.natAbs r.den = 1 from r.reduced] at t
  omega

private lemma irr4 : Irreducible p4 := by
  have d : p4.natDegree = 3 := by unfold p4; compute_degree!
  apply smallIrred p4 (by omega)
  intro r h
  norm_num [p4] at h
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [← Rat.num_div_den r] at h
  field_simp at h
  have e : 5*r.num^3-10*r.num^2*(r.den : ℤ)+9*r.num*(r.den : ℤ)^2-3*(r.den : ℤ)^3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith only [h]
  have t := congrArg (fun n : ℤ => (n : ZMod 2)) e
  push_cast at t
  have test : ∀ x y : ZMod 2, 5*x^3-10*x^2*y+9*x*y^2-3*y^3 = 0 → x = 0 ∧ y = 0 := by decide
  exact parity r (test _ _ t)

private lemma irr5 : Irreducible p5 := by
  have d : p5.natDegree = 3 := by unfold p5; compute_degree!
  apply smallIrred p5 (by omega)
  intro r h
  norm_num [p5] at h
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [← Rat.num_div_den r] at h
  field_simp at h
  have e : 3*r.num^3-7*r.num^2*(r.den : ℤ)+10*r.num*(r.den : ℤ)^2-5*(r.den : ℤ)^3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith only [h]
  have t := congrArg (fun n : ℤ => (n : ZMod 2)) e
  push_cast at t
  have test : ∀ x y : ZMod 2, 3*x^3-7*x^2*y+10*x*y^2-5*y^3 = 0 → x = 0 ∧ y = 0 := by decide
  exact parity r (test _ _ t)

-- MVT in increment form keeps divisions out of the comparison proofs.
private lemma increment {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ f b - f a = g x * (b-a) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => h y)
  exact ⟨x,hx.1,hx.2,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp e).symm⟩

private lemma chord {f g j : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (d : ∀ x, HasDerivAt g (j x) x)
    (s : ∀ x, 0 ≤ x → x ≤ 1/2 → j x ≤ 0)
    (l : f 0 = 0) (r : f (1/2) = 0) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) :
    0 ≤ f x := by
  rcases a.eq_or_lt with e|a
  · rw [← e,l]
  rcases b.eq_or_lt with e|b
  · rw [e,r]
  by_contra! hn
  obtain ⟨u,hu,ux,eu⟩ := increment h a
  obtain ⟨v,xv,hv,ev⟩ := increment h b
  have gu : g u < 0 := by
    by_contra! t
    linarith [mul_nonneg t (sub_nonneg.mpr a.le)]
  have gv : 0 < g v := by
    by_contra! t
    linarith [mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr b.le)]
  obtain ⟨w,uw,wv,ew⟩ := increment d (ux.trans xv)
  linarith [mul_nonpos_of_nonpos_of_nonneg (s w (by linarith) (by linarith))
    (sub_nonneg.mpr (ux.trans xv).le)]

private lemma rising {f g j : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (d : ∀ x, HasDerivAt g (j x) x) (s : ∀ x, 0 ≤ x → 0 ≤ j x)
    (l : g 0 = 0) {b : ℝ} (hb : 0 ≤ b) : f 0 ≤ f b := by
  rcases hb.eq_or_lt with e|hb
  · rw [e]
  obtain ⟨u,hu,ub,eu⟩ := increment h hb
  obtain ⟨v,hv,vu,ev⟩ := increment d hu
  have t : 0 ≤ g u := by linarith [mul_nonneg (s v hv.le) (sub_nonneg.mpr hu.le)]
  linarith [mul_nonneg t (sub_nonneg.mpr hb.le)]

private noncomputable def H (k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^(k+1) * aeval z (Polynomial.bernoulli (2*k+1)) / ((2*k+1 : ℕ) : ℂ)

private noncomputable def V (k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^(k+1) * aeval z (Polynomial.bernoulli (2*k))

private noncomputable def M (k : ℕ) : ℝ := (2*(k : ℝ)+2)*(2*k+1)

private lemma mp (k : ℕ) : 0 < M k := by unfold M; positivity

private lemma dh (k : ℕ) (z : ℂ) : HasDerivAt (H k) (V k z) z := by
  refine (((Polynomial.hasDerivAt_aeval (Polynomial.bernoulli (2*k+1)) z).const_mul
    ((-1 : ℂ)^(k+1))).div_const ((2*k+1 : ℕ) : ℂ)).congr_deriv ?_
  rw [derivative_bernoulli, Nat.add_sub_cancel, map_mul, map_natCast]
  unfold V
  have hn : ((2*k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  field_simp <;> ring

private lemma dv (k : ℕ) (z : ℂ) :
    HasDerivAt (V (k+1)) (-(M k : ℂ) * H k z) z := by
  refine ((Polynomial.hasDerivAt_aeval (Polynomial.bernoulli (2*(k+1))) z).const_mul
    ((-1 : ℂ)^(k+1+1))).congr_deriv ?_
  rw [derivative_bernoulli, show 2*(k+1)-1 = 2*k+1 by omega, map_mul, map_natCast,
    pow_succ (-1 : ℂ) (k+1)]
  unfold H M
  push_cast
  have hn : 2*(k : ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  field_simp
  <;> ring

private lemma flip (k : ℕ) (z : ℂ) : H k (1-z) = -H k z := by
  have e := congrArg (aeval z) (reflect k)
  rw [aeval_comp, map_sub, map_one, aeval_X, map_neg] at e
  unfold H
  rw [e,mul_neg,neg_div]

private lemma ends (k : ℕ) (hk : 0 < k) : H k 0 = 0 ∧ H k (1/2) = 0 := by
  have t : H k 1 = 0 := by
    simp only [H, aeval_def, eval₂_at_one, vanish k hk, map_zero, mul_zero, zero_div]
  constructor
  · have e := flip k 0
    rw [sub_zero,t] at e
    exact neg_eq_zero.mp e.symm
  · have e := flip k (1/2)
    rw [show (1-1/2 : ℂ) = 1/2 by norm_num] at e
    linear_combination e / 2

private lemma shift (k : ℕ) (hk : 0 < k) (z : ℂ) :
    aeval z (faulhaber (2*k)) = (-1 : ℂ)^(k+1) * H k z + z^(2*k) := by
  have s := bernoulli_comp_one_add_X (2*k+1)
  rw [Nat.add_sub_cancel, nsmul_eq_mul] at s
  have hn : ((2*k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  rw [faulhaber, vanish k hk, map_zero, sub_zero, add_comm X 1, s, map_mul, aeval_C,
    map_inv₀, map_natCast, map_add, map_mul, map_natCast, map_pow, aeval_X, H,
    ← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  field_simp
  <;> ring

private lemma base (z : ℂ) : H 1 z = z*(1/2-z)*(1-z)/3 := by
  have s := shift 1 (by decide) z
  simp only [mul_one, two, U, map_mul, map_add, aeval_X, aeval_C, map_div₀, map_one, map_ofNat] at s
  norm_num at s
  linear_combination -s

private lemma realEval (p : ℚ[X]) (x : ℝ) : (aeval (x : ℂ) p).im = 0 := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact Complex.ratCast_im a
  | add p q h g => simp [h,g]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Complex.mul_im,h]
    simp

private noncomputable def G (k : ℕ) (x b : ℝ) : ℝ :=
  (H k ((x : ℂ) + b * Complex.I)).re

private noncomputable def T (k : ℕ) (x b : ℝ) : ℝ :=
  (V k ((x : ℂ) + b * Complex.I) * Complex.I).re

private lemma lineD (x : ℝ) (b : ℂ) :
    HasDerivAt (fun t : ℂ => (x : ℂ) + t * Complex.I) Complex.I b :=
  (hasDerivAt_mul_const Complex.I).const_add _

private lemma dg (k : ℕ) (x b : ℝ) : HasDerivAt (G k x) (T k x b) b :=
  ((dh k _).comp (b : ℂ) (lineD x b)).real_of_complex

private lemma dt (k : ℕ) (x b : ℝ) :
    HasDerivAt (T (k+1) x) (M k * G k x b) b := by
  have h := (((dv k ((x : ℂ) + b * Complex.I)).comp (b : ℂ) (lineD x b)).mul_const Complex.I)
  refine (HasDerivAt.real_of_complex (z := b) h).congr_deriv ?_
  simp only [Function.comp_apply, mul_assoc, Complex.I_mul_I, mul_neg_one, mul_neg, neg_mul,
    neg_neg, mul_one, Complex.re_ofReal_mul, G]

private lemma tzero (k : ℕ) (x : ℝ) : T k x 0 = 0 := by
  have e : (-1 : ℂ)^(k+1) = (((-1 : ℝ)^(k+1) : ℝ) : ℂ) := by push_cast <;> rfl
  simp only [T, V, Complex.ofReal_zero, zero_mul, add_zero, Complex.mul_I_re, e,
    Complex.im_ofReal_mul, realEval, mul_zero, neg_zero]

private noncomputable def q (x : ℝ) := x*(1/2-x)
private noncomputable def w (x : ℝ) := q x * (1/4 + q x) / 12
private noncomputable def dw (x : ℝ) := (1/2-2*x)*(1/4+2*q x)/12

private lemma dq (x : ℝ) : HasDerivAt q (1/2-2*x) x := by
  refine ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1/2))).congr_deriv ?_
  ring

private lemma wD (x : ℝ) : HasDerivAt w (dw x) x := by
  refine (((dq x).mul ((dq x).const_add (1/4))).div_const 12).congr_deriv ?_
  unfold dw
  ring

private lemma wDD (x : ℝ) : HasDerivAt dw (-q x) x := by
  refine (((((hasDerivAt_id' x).const_mul 2).const_sub (1/2)).mul
    (((dq x).const_mul 2).const_add (1/4))).div_const 12).congr_deriv ?_
  unfold q
  ring

private noncomputable def c : ℕ → ℝ
  | 0 => 1
  | 1 => 1/6
  | k+2 => M (k+1) * c (k+1) / 48

private lemma stepC (k : ℕ) (hk : 0 < k) : c (k+1) = M k * c k / 48 := by
  cases k with
  | zero => omega
  | succ k => rfl

private lemma cp (k : ℕ) (hk : 0 < k) : 0 < c k := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [c]
  | succ k hk ih => rw [stepC k hk]; exact div_pos (mul_pos (mp k) ih) (by norm_num)

private lemma qpos {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) : 0 ≤ q x :=
  mul_nonneg a (sub_nonneg.mpr b)

private lemma baseLine (x y : ℝ) :
    G 1 x y = q x * (1-x)/3 + (1/2-x)*y^2 := by
  unfold G q
  rw [base]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  <;> ring

private lemma axis (k : ℕ) (hk : 0 < k) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → c k * q x ≤ (H k x).re := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x a b
    have e := baseLine x 0
    simp [G] at e
    rw [e, show c 1 = 1/6 by norm_num [c]]
    nlinarith [mul_nonneg (qpos a b) (sub_nonneg.mpr b)]
  | succ k hk ih =>
    let A := M k * c k
    let f := fun x : ℝ => (H (k+1) x).re - A * w x
    let g := fun x : ℝ => (V (k+1) x).re - A * dw x
    let j := fun x : ℝ => -(M k * (H k x).re) - A * (-q x)
    have df : ∀ x, HasDerivAt f (g x) x := fun x =>
      (dh (k+1) (x : ℂ)).real_of_complex.sub ((wD x).const_mul A)
    have dg' : ∀ x, HasDerivAt g (j x) x := by
      intro x
      refine ((dv k (x : ℂ)).real_of_complex.sub ((wDD x).const_mul A)).congr_deriv ?_
      simp only [j, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    have sj : ∀ x, 0 ≤ x → x ≤ 1/2 → j x ≤ 0 := by
      intro x a b
      dsimp only [j,A]
      linarith only [mul_le_mul_of_nonneg_left (ih x a b) (mp k).le]
    obtain ⟨l,r⟩ := ends (k+1) (by omega)
    have fl : f 0 = 0 := by simp [f,l,w,q]
    have fr : f (1/2) = 0 := by norm_num [f,r,w,q]
    intro x a b
    have t := chord df dg' sj fl fr a b
    have ha : 0 < A := mul_pos (mp k) (cp k hk)
    rw [stepC k hk]
    change A / 48 * q x ≤ _
    dsimp only [f,w] at t
    linarith only [t,mul_nonneg ha.le (sq_nonneg (q x))]

private lemma bound (k : ℕ) (hk : 0 < k) (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/2) :
    ∀ y : ℝ, 0 ≤ y → c k * q x ≤ G k x y := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro y _
    have e := axis 1 (by decide) x a b
    have t := baseLine x 0
    simp [G] at t
    rw [baseLine]
    linarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg y)]
  | succ k hk ih =>
    intro y hy
    have t : G (k+1) x 0 ≤ G (k+1) x y :=
      rising (dg (k+1) x) (dt k x) (fun u hu => mul_nonneg (mp k).le
        ((mul_nonneg (cp k hk).le (qpos a b)).trans (ih u hu))) (tzero _ _) hy
    refine le_trans ?_ t
    simpa [G] using axis (k+1) (by omega) x a b

private lemma persist {K : ℕ} {L R D : ℝ} (hK : 3 ≤ K)
    (d : 0 ≤ D) (u : D ≤ 1) (e : D^(2*K) < c K * (L*(1/2-R)))
    (k : ℕ) (hk : K ≤ k) : D^(2*k) < c k * (L*(1/2-R)) := by
  induction k, hk using Nat.le_induction with
  | base => exact e
  | succ k hk ih =>
    have t : (3 : ℝ) ≤ k := by exact_mod_cast hK.trans hk
    have m : D^2 ≤ M k / 48 := by
      unfold M
      nlinarith [mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ (k : ℝ) by positivity)]
    rw [stepC k (by omega), Nat.mul_succ, pow_add]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (pow_nonneg d _))
    have s := mul_lt_mul_of_pos_right ih (div_pos (mp k) (show (0 : ℝ) < 48 by norm_num))
    linarith only [s]

private lemma testPoint {K k : ℕ} {L R D : ℝ} {z : ℂ} (hK : 3 ≤ K) (hk : K ≤ k)
    (l : 0 ≤ L) (r : R ≤ 1/2) (d : 0 ≤ D) (u : D ≤ 1)
    (e : D^(2*K) < c K * (L*(1/2-R))) (n : ‖z‖ ≤ D)
    {x : ℝ} (a : L ≤ x) (b : x ≤ R) (v : c k * q x ≤ |(H k z).re|) :
    aeval z (faulhaber (2*k)) ≠ 0 := by
  have t : ‖z^(2*k)‖ < ‖H k z‖ := by
    rw [norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg z) n _) ((persist hK d u e k hk).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul a (sub_le_sub_left b _) (sub_nonneg.mpr r)
        (l.trans a)) (cp k (by omega)).le).trans (v.trans (Complex.abs_re_le_norm _))))
  rw [shift k (by omega)]
  intro h
  have s := congrArg (fun w : ℂ => ‖w‖) (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_neg] at s
  exact t.ne s.symm

private lemma leftBound (k : ℕ) (hk : 0 < k) (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/2) :
    c k * q x ≤ |(H k x).re| := (axis k hk x a b).trans (le_abs_self _)

private lemma rightBound (k : ℕ) (hk : 5 < k) (x : ℝ) (a : 0.51 ≤ x) (b : x ≤ 0.62) :
    aeval (x : ℂ) (faulhaber (2*k)) ≠ 0 := by
  have e : H k ((1-x : ℝ) : ℂ) = -H k x := by push_cast; exact flip k x
  have v := axis k (by omega) (1-x) (by linarith) (by linarith)
  rw [e,Complex.neg_re] at v
  by_cases h : k = 6
  · subst k
    have t : 0 < c 6 * q (1-x) := mul_pos (cp 6 (by decide))
      (mul_pos (by linarith) (by linarith))
    rw [shift 6 (by decide)]
    intro hz
    have s := congrArg Complex.re hz
    rw [Complex.add_re, ← Complex.ofReal_pow x (2*6), Complex.ofReal_re] at s
    norm_num at s
    linarith [show (0 : ℝ) < x^12 by exact pow_pos (by linarith) _]
  refine testPoint (K := 7) (D := 0.62) (L := 0.37) (R := 0.49) (x := 1-x)
    (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [c,M]) ?_ (by linarith) (by linarith) (v.trans (neg_le_abs _))
  rw [Complex.norm_of_nonneg (by linarith : 0 ≤ x)]
  exact b

private lemma witness {k : ℕ} {P Q : ℚ[X]}
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U)
    (hp : Irreducible P) (z : ℂ) (root : aeval (z*(z+1)) P = 0)
    (hn : aeval z (faulhaber (2*k)) ≠ 0) : IsCoprime P Q := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨S,rfl⟩
  apply hn
  simp only [hq,aeval_comp,U,map_mul,map_add,aeval_X,map_one,root,zero_mul,mul_zero]

private lemma complexRoot :
    ∃ a b : ℝ, 0.38 ≤ a ∧ a ≤ 0.39 ∧ 0 ≤ b ∧ b ≤ 0.17 ∧
      aeval (((a : ℂ)+b*Complex.I)*((a : ℂ)+b*Complex.I+1)) p3 = 0 := by
  let t := Real.sqrt (31/48)
  have ts : t^2 = 31/48 := Real.sq_sqrt (by norm_num)
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have tl : 0.803 ≤ t := by nlinarith
  have tr : t ≤ 0.804 := by nlinarith
  let u := Real.sqrt ((t+3/4)/2)
  let b := Real.sqrt ((t-3/4)/2)
  have up : 0 ≤ u := Real.sqrt_nonneg _
  have bp : 0 ≤ b := Real.sqrt_nonneg _
  have us : u^2 = (t+3/4)/2 := Real.sq_sqrt (by linarith)
  have bs : b^2 = (t-3/4)/2 := Real.sq_sqrt (by linarith)
  refine ⟨u-1/2,b,by nlinarith,by nlinarith,bp,by nlinarith,?_⟩
  have h : (2*u*b)^2 = 1/12 := by
    rw [mul_pow, mul_pow, us, bs]
    linarith only [ts]
  let z : ℂ := ((u-1/2 : ℝ) : ℂ) + b*Complex.I
  have e : z*(z+1) = 1/2 + ((2*u*b : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext
    · norm_num [z, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      <;> linarith only [us,bs]
    · norm_num [z, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      <;> ring
  change aeval (z*(z+1)) p3 = 0
  rw [e]
  have hs : (((2*u*b : ℝ) : ℂ)*Complex.I)^2 = -1/12 := by
    rw [mul_pow, ← Complex.ofReal_pow, h, Complex.I_sq]
    norm_num
  simp only [p3,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_one]
  linear_combination 3 * hs

private lemma cop3 {k : ℕ} {Q : ℚ[X]} (hk : 3 < k)
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U) : IsCoprime p3 Q := by
  obtain ⟨a,b,l,r,p,s,e⟩ := complexRoot
  let z : ℂ := (a : ℂ) + b*Complex.I
  have n : ‖z‖ ≤ 0.43 := by
    have t : ‖z‖^2 = a*a+b*b := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [z]
    nlinarith [norm_nonneg z]
  refine witness hq irr3 z e ?_
  refine testPoint (K := 4) (D := 0.43) (L := 0.38) (R := 0.39) (by decide)
    hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c,M])
    n l r ?_
  exact (bound k (by omega) a (by linarith) (by linarith) b p).trans (le_abs_self _)

private lemma cop2 {k : ℕ} {Q : ℚ[X]} (hk : 2 < k)
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U) : IsCoprime p2 Q := by
  let F := fun x : ℝ => 3*(x*(x+1))-1
  obtain ⟨x,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0.25 : ℝ) ≤ 0.27 by norm_num)
    (show ContinuousOn F _ by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F 0.25) (F 0.27) from ⟨by norm_num [F], by norm_num [F]⟩)
  refine witness hq (irreducible_of_degree_eq_one (by unfold p2; compute_degree!)) x ?_ ?_
  · have t := congrArg Complex.ofReal e
    unfold F at t
    push_cast at t
    simpa only [p2,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_one] using t
  · have n : ‖(x : ℂ)‖ ≤ 0.27 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)]
      exact r
    exact testPoint (K := 3) (D := 0.27) (L := 0.25) (R := 0.27) (by decide)
      hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c,M])
      n l r (leftBound k (by omega) x (by linarith) (by linarith))

private lemma cop4 {k : ℕ} {Q : ℚ[X]} (hk : 4 < k)
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U) : IsCoprime p4 Q := by
  let F := fun x : ℝ => 5*(x*(x+1))^3-10*(x*(x+1))^2+9*(x*(x+1))-3
  obtain ⟨x,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0.44 : ℝ) ≤ 0.45 by norm_num)
    (show ContinuousOn F _ by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F 0.44) (F 0.45) from ⟨by norm_num [F], by norm_num [F]⟩)
  refine witness hq irr4 x ?_ ?_
  · have t := congrArg Complex.ofReal e
    unfold F at t
    push_cast at t
    simpa only [p4,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_one] using t
  · have n : ‖(x : ℂ)‖ ≤ 0.45 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)]
      exact r
    exact testPoint (K := 5) (D := 0.45) (L := 0.44) (R := 0.45) (by decide)
      hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c,M])
      n l r (leftBound k (by omega) x (by linarith) (by linarith))

private lemma cop5 {k : ℕ} {Q : ℚ[X]} (hk : 5 < k)
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U) : IsCoprime p5 Q := by
  let F := fun x : ℝ => 3*(x*(x+1))^3-7*(x*(x+1))^2+10*(x*(x+1))-5
  obtain ⟨x,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0.51 : ℝ) ≤ 0.52 by norm_num)
    (show ContinuousOn F _ by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F 0.51) (F 0.52) from ⟨by norm_num [F], by norm_num [F]⟩)
  refine witness hq irr5 x ?_ ?_
  · have t := congrArg Complex.ofReal e
    unfold F at t
    push_cast at t
    simpa only [p5,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_one] using t
  · exact rightBound k hk x (by linarith) (by linarith)

private lemma copLin {k : ℕ} {Q : ℚ[X]} (hk : 5 < k)
    (hq : faulhaber (2*k) = faulhaber 2 * Q.comp U) : IsCoprime lin Q := by
  let F := fun x : ℝ => (x*(x+1))-1
  obtain ⟨x,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0.61 : ℝ) ≤ 0.62 by norm_num)
    (show ContinuousOn F _ by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F 0.61) (F 0.62) from ⟨by norm_num [F], by norm_num [F]⟩)
  refine witness hq (irreducible_of_degree_eq_one (by unfold lin; compute_degree!)) x ?_ ?_
  · have t := congrArg Complex.ofReal e
    unfold F at t
    push_cast at t
    simpa only [lin,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_one] using t
  · exact rightBound k hk x (by linarith) (by linarith)

private lemma liftBezout {a b : ℕ} {P Q : ℚ[X]}
    (hp : faulhaber (2*a) = faulhaber 2 * P.comp U)
    (hq : faulhaber (2*b) = faulhaber 2 * Q.comp U) (h : IsCoprime P Q) :
    Associated (gcd (faulhaber (2*a)) (faulhaber (2*b))) (faulhaber 2) := by
  obtain ⟨A,B,e⟩ := h
  have t := congrArg (fun p : ℚ[X] => p.comp U) e
  simp only [add_comp,mul_comp,one_comp] at t
  apply associated_of_dvd_dvd
  · have v : faulhaber 2 =
        A.comp U * faulhaber (2*a) + B.comp U * faulhaber (2*b) := by
      rw [hp,hq]
      linear_combination -(faulhaber 2) * t
    rw [v]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
  · exact dvd_gcd ⟨_,hp⟩ ⟨_,hq⟩

private lemma scale {P Q : ℚ[X]} {r : ℚ} (hr : r ≠ 0) (h : IsCoprime P Q) :
    IsCoprime (C r * P) Q :=
  (isCoprime_mul_unit_left_left (hr.isUnit.map (C : ℚ →+* ℚ[X])) _ _).mpr h

private lemma ordered (h1 : H1) (h2 : H2) (a b : ℕ) (ha : 1 < a) (hb : a < b) :
    Associated (gcd (faulhaber (2*a)) (faulhaber (2*b))) (faulhaber 2) := by
  obtain ⟨Q,hq⟩ := factor b (by omega)
  by_cases ht : 5 < a
  · obtain ⟨P,hp⟩ := factor a ha
    apply liftBezout hp hq
    by_cases e : a % 2 = 0
    · exact h1 a b ht hb e P Q hp hq
    · exact h2 a b ht hb (by omega) P Q hp hq
  rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by omega) with rfl|rfl|rfl|rfl
  · exact liftBezout (a := 2) row2 hq (scale (by norm_num) (cop2 hb hq))
  · exact liftBezout (a := 3) row3 hq (scale (by norm_num) (cop3 hb hq))
  · exact liftBezout (a := 4) row4 hq (scale (by norm_num) (cop4 hb hq))
  · exact liftBezout (a := 5) row5 hq (scale (by norm_num) ((copLin hb hq).mul_left (cop5 hb hq)))

end Helpers

theorem main : H1 → H2 → OMA.R_mo_490214_R3.H2 := by
  intro h1 h2 m n hm hn hne em en
  obtain ⟨a,rfl⟩ : ∃ a, m = 2*a := ⟨m/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, n = 2*b := ⟨n/2,by omega⟩
  rcases lt_or_gt_of_ne (show a ≠ b by omega) with h|h
  · exact ordered h1 h2 a b (by omega) h
  · exact (gcd_comm' _ _).trans (ordered h1 h2 b a (by omega) h)

end OMA.R_mo_490214_R3_H2_R1
