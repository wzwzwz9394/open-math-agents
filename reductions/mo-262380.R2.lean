import OMAStatements.S_mo_262380

/-!
# Binary residue tests for simple roots of mock theta truncations

Reduction mo-262380.R2 for the question of T. Amdeberhan.
Credit: @MonMothma1ABY.

Start with an integral square divisor and a root x of its reduction modulo two.
The least order m of x is odd. The defect D records the first correction to
squaring. Besides the vanishing of the polynomial and derivative we obtain
two defect tests and a compatibility equation for second defects and Taylor
coefficients. All five tests survive truncation at 2m.

The three independent questions concern the sum before the last two terms,
the sum missing exactly its last term, and the sum from a complete period
onward. In the first two cases a Frobenius return must occur before k²/2.
At the boundary, the full normalized value must be one or zero. Projection
onto a missing pentagonal residue and then a critical residue gives descent.
It excludes prime orders with full binary orbit, powers of three, and large
classes of prime powers. A separate quadratic sum gives a fourth-power
orbit obstruction for full periods coprime to three.

These are sufficient finite-field exclusions. Their truth is still open.
The split differs from R1, which classifies integral factors by torsion.
-/

namespace OMA.R_mo_262380_R2
open Finset

-- Credit: @IbnouT for MockThetaEndpoint via LTS Wiki, including theta_iterate and duality.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/mo-262380.R1.H1.R1.H2.lean#L15-L468 (via LTS Wiki)
-- The endpoint calculation is adapted to use ordinary finite products.

set_option maxHeartbeats 4000000 in
theorem weighted {R : Type*} [CommRing R] [CharP R 2] :
    ∀ {u : ℕ} {q e : R}, Odd u → q^u=1 → e^3=0 →
    e^2 * (∑ n ∈ range u, ∏ j ∈ range n, (1-q^(j+1))) =
      e^2 * ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(a*(3*a+1)/2) else 0 := by
  let poch (q a : R) : ℕ → R := Nat.rec (motive := fun _ => R) 1 (fun n r => r*(1-a*q^(n+1)))
  have p_zero (q a : R) : poch q a 0=1 := rfl
  have p_succ (q a : R) (n : ℕ) : poch q a (n+1)=poch q a n*(1-a*q^(n+1)) := rfl
  have p_product (q : R) (n : ℕ) : poch q 1 n = ∏ j ∈ range n, (1-q^(j+1)) := by
    induction n with
    | zero => simp [p_zero]
    | succ n ih => rw [p_succ,ih,one_mul,prod_range_succ]
  let gen (N : ℕ) (q a y : R) : R :=
    ∑ n ∈ range N, poch q a n * y^n

  have poch_first (q a : R) (n : ℕ) :
      poch q a (n+1) = (1-a*q)*poch q (a*q) n := by
    induction n with
    | zero => simp [p_zero,p_succ]
    | succ n ih =>
      change poch q a (n+1) * (1-a*q^(n+1+1)) =
        (1-a*q)*(poch q (a*q) n * (1-a*q*q^(n+1)))
      rw [ih, pow_succ q (n+1)]
      ring

  have remove_first (q a y : R) (N : ℕ) :
      ∑ n ∈ range N, poch q a (n+1)*y^(n+1) = y*(1-a*q)*gen N q (a*q) y := by
    unfold gen
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [poch_first, pow_succ]
    ring

  have shift_sum (f : ℕ → R) (N : ℕ) :
      (∑ n ∈ range N, f (n+1)) + f 0 = (∑ n ∈ range N, f n) + f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ f]; linear_combination ih

  have gen_first {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
      gen N q a y = 1+y*(1-a*q)*gen N q (a*q) y := by
    have h := shift_sum (fun n => poch q a n*y^n) N
    rw [remove_first, hz] at h
    simpa [gen, p_zero,p_succ, add_comm] using h.symm

  have gen_difference {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
      (1-y)*gen N q a y = 1-a*q*y*gen N q a (q*y) := by
    have h := shift_sum (fun n => poch q a n*y^n) N
    have hsum : (∑ n ∈ range N, poch q a (n+1)*y^(n+1)) =
        y*gen N q a y - a*q*y*gen N q a (q*y) := by
      simp only [gen, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      simp only [p_succ, pow_succ, mul_pow]
      ring
    rw [hsum, hz] at h
    simp only [p_zero, pow_zero, one_mul, zero_mul, add_zero] at h
    change (1-y)*(∑ n ∈ range N, poch q a n*y^n) = _
    unfold gen at h ⊢
    linear_combination -h

  let theta (N : ℕ) (q x : R) := (1-x)*gen N q x x
  have theta_eq (N : ℕ) (q x : R) : theta N q x=(1-x)*gen N q x x := rfl
  have theta_step {N : ℕ} {q x : R} (hz : poch q x N = 0) :
      theta N q x = 1-q*x^2-q^2*x^3*theta N q (q*x) := by
    rw [theta_eq, gen_difference hz, gen_first (y := q*x) hz]
    unfold theta
    rw [mul_comm x q]
    ring

  let pent (a : ℕ) := a*(3*a+1)/2

  have pent_add (a : ℕ) : pent (a+1) = pent a + 3*a+2 := by
    unfold pent
    have h : (a+1)*(3*(a+1)+1) = a*(3*a+1) + 2*(3*a+2) := by ring
    rw [h]
    omega

  have theta_iterate (q x : R) (N k : ℕ)
      (hz : ∀ j < k, poch q (q^j*x) N = 0) :
      theta N q x =
        (∑ a ∈ range k, (-1:R)^a*x^(3*a)*q^(pent a)*(1-q^(2*a+1)*x^2))
        + (-1:R)^k*x^(3*k)*q^(pent k)*theta N q (q^k*x) := by
    induction k with
    | zero => simp [pent]
    | succ k ih =>
      have h := ih (fun j hj => hz j (by omega))
      have eqn := theta_step (hz k (by omega))
      rw [eqn] at h
      rw [Finset.sum_range_succ, pent_add]
      rw [show 3*(k+1) = 3*k+3 by omega, pow_add x,
        show pent k + 3*k + 2 = pent k + (3*k+2) by omega, pow_add q]
      rw [pow_succ (-1:R), pow_succ q k]
      have hq : q * (q^k*x) = (q^k*q)*x := by ring
      rw [hq] at h
      rw [h]
      simp only [mul_pow, ← pow_mul]
      rw [show k*2=2*k by omega,show k*3=3*k by omega]
      simp only [pow_add]
      ring

  have poch_blocks (q a : R) (n m : ℕ) :
      poch q a (n+m) = poch q a n * poch q (a*q^n) m := by
    induction m with
    | zero => simp [p_zero]
    | succ m ih =>
      change poch q a (n+m) * (1-a*q^(n+m+1)) =
        poch q a n * (poch q (a*q^n) m * (1-(a*q^n)*q^(m+1)))
      rw [ih,show n+m+1=n+(m+1) by omega, pow_add]
      ring

  have poch_factor {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (q a : R) :
      1-a*q^l ∣ poch q a n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [p_succ]
      rcases Nat.eq_or_lt_of_le hn with h | h
      · rw [h]; exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (ih (by omega)) _

  have poch_zero_three_blocks {u : ℕ} (q e : R) (hq : q^u=1) (he : e^3=0)
      (j : ℕ) (hj : j < u) : poch q (q^j*(1+e)) (3*u) = 0 := by
    have hd := poch_factor (l := u-j) (n := u) (by omega) (by omega) q (q^j*(1+e))
    have hz : 1-(q^j*(1+e))*q^(u-j) = -e := by
      have hh : q^j * q^(u-j) = 1 := by rw [← pow_add,show j+(u-j)=u by omega,hq]
      calc
        _ = 1-(q^j*q^(u-j))*(1+e) := by ring
        _ = -e := by rw [hh]; ring
    rw [hz] at hd
    obtain ⟨b,hb⟩ := hd
    rw [show 3*u=u+(u+u) by omega, poch_blocks, hq, mul_one,
      poch_blocks q _ u u, hq, mul_one, hb]
    linear_combination -b^3*he

  have power_two_terms (e : R) (he : e^3=0) (n : ℕ) :
      (1+e)^n = 1+(n:R)*e+(n.choose 2:R)*e^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih]
      simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
      linear_combination (n.choose 2:R)*he

  have vanish_gen_tail {q : R} {u n : ℕ} (hu : 0 < u) (hq : q^u=1)
      (hn : u ≤ n) : poch q 1 n = 0 := by
    have h := poch_factor (l := u) (n := n) hu hn q 1
    simpa [hq] using h

  have stable_gen {q : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) :
      gen (3*u) q 1 1 = gen u q 1 1 := by
    simp only [gen,one_pow,mul_one]
    rw [show 3*u = u + (2*u) by omega, sum_range_add]
    have h : (∑ j ∈ range (2*u), poch q 1 (u+j))=0 :=
      sum_eq_zero (fun j _ => vanish_gen_tail hu hq (by omega))
    rw [h,add_zero]

  have sq_poch (q e : R) (he : e^3=0) (n : ℕ) :
      e^2 * poch q (1+e) n = e^2 * poch q 1 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [p_succ, one_mul]
      linear_combination (1-q^(n+1))*ih - (poch q (1+e) n * q^(n+1))*he

  have sq_power (e : R) (he : e^3=0) (n : ℕ) :
      e^2*(1+e)^n = e^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linear_combination (1+e)*ih + he

  have sq_gen (q e : R) (he : e^3=0) (n : ℕ) :
      e^2 * gen n q (1+e) (1+e) = e^2 * gen n q 1 1 := by
    simp only [gen,mul_sum,one_pow,mul_one]
    apply sum_congr rfl
    intro j _
    calc
      _ = (e^2*(1+e)^j)*poch q (1+e) j := by ring
      _ = _ := by rw [sq_power e he, sq_poch q e he]

  have odd_left {u : ℕ} {q e : R} (hu : Odd u) (hq : q^u=1) (he : e^3=0) :
      (1+(1+e)^(3*u))*theta (3*u) q (1+e) = e^2 * gen u q 1 1 := by
    obtain ⟨v,rfl⟩ := hu
    have hone : (↑(3*(2*v+1)):R)=1 := by
      push_cast
      have h2 := CharP.cast_eq_zero R 2
      norm_num at h2 ⊢
      rw [h2]
      ring_nf
      linear_combination h2
    rw [theta_eq,power_two_terms e he,hone]
    have h := CharP.cast_eq_zero R 2
    have hneg : (-1:R)=1 := by linear_combination -h
    have h' : (1+(1+(1:R)*e+(↑((3*(2*v+1)).choose 2):R)*e^2))*(1-(1+e)) = e^2 := by
      linear_combination -(↑((3*(2*v+1)).choose 2):R)*he - (e+e^2)*h
    rw [← mul_assoc,h',sq_gen q e he,stable_gen (by omega) hq]
  have pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h : pent (a+1) = pent a+3*a+2 := by
        unfold pent
        rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
        omega
      rw [h]
      nlinarith only [ih]

  have power_mod {q : R} {u : ℕ} (hq : q^u=1) (n : ℕ) :
      q^(n%u) = q^n := by
    conv_rhs => rw [← Nat.mod_add_div n u, pow_add, pow_mul, hq, one_pow, mul_one]

  have reflected_power {u a : ℕ} {q : R} (hu : Odd u) (hq : q^u=1)
      (ha : a<u) : q^(pent (u-1-a)+2*(u-1-a)+1) = q^(pent a) := by
    obtain ⟨m,rfl⟩ := hu
    let b := 2*m+1-1-a
    have H : a+b=2*m := by dsimp [b]; omega
    have E : pent b+2*b+1+(2*m+1)*(3*a) = pent a+(2*m+1)*(3*m+1) := by
      have h₁ := pent_double a
      have h₂ := pent_double b
      zify at H h₁ h₂ ⊢
      apply (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp
      linear_combination h₂-h₁+(3*(b:ℤ)-3*(a:ℤ)+6*(m:ℤ)+5)*H
    have Z := congrArg (fun n : ℕ => q^n) E
    simpa only [pow_add q (pent b+2*b+1),pow_add q (pent a),pow_mul q (2*m+1),
      hq,one_pow,mul_one] using Z

  have paired_power {u a : ℕ} {e : R} (hu : Odd u)
      (he : e^3=0) (ha : a<u) :
      (1+e)^(3*a)+(1+e)^(3*(u-1-a)+2) =
        if a%2=(u-1)/2%2 then e^2 else 0 := by
    have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
    have h4 : (1+e)^4=1 := by
      linear_combination (e+4)*he + (2*e+3*e^2)*h2
    have hl := power_mod h4 (3*a)
    have hr := power_mod h4 (3*(u-1-a)+2)
    rw [←hl,←hr]
    obtain ⟨m,rfl⟩ := hu
    have ham : a ≤ 2*m := by omega
    have H : ((3*(2*m+1-1-a)+2)%4 + (3*a)%4)%4 = (6*(m%2)+2)%4 := by
      rw [← Nat.add_mod, show 3*(2*m+1-1-a)+2+3*a=6*m+2 by omega]
      have hh := Nat.mod_add_div m 2
      omega
    have par : (3*a)%4%2=a%2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),Nat.mul_mod]
      simp
    by_cases A : a%2=m%2
    · rw [if_pos (by omega)]
      have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
      interval_cases h : (3*a)%4 <;>
        first
        | rw [show (3*(2*m+1-1-a)+2)%4=2 by omega]; linear_combination h2*(1+e)
        | rw [show (3*(2*m+1-1-a)+2)%4=3 by omega]; linear_combination he+h2*(1+2*e+e^2)
        | rw [show (3*(2*m+1-1-a)+2)%4=0 by omega]; linear_combination h2*(1+e)
        | rw [show (3*(2*m+1-1-a)+2)%4=1 by omega]; linear_combination he+h2*(1+2*e+e^2)
    · have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
      have hh : (3*(2*m+1-1-a)+2)%4=(3*a)%4 := by
        interval_cases h : (3*a)%4 <;> omega
      rw [if_neg (by omega),hh]
      linear_combination (1+e)^((3*a)%4)*h2

  have weighted_pentagonal {u : ℕ} {q e : R}
      (hu : Odd u) (hq : q^u=1) (he : e^3=0) :
      e^2 * gen u q 1 1 =
        e^2 * ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
    let x := 1+e
    let T := theta (3*u) q x
    have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
    have hm : (-1:R)=1 := by linear_combination -h2
    have hsub (c d : R) : c-d=c+d := by linear_combination -d*h2
    have hp : q^(pent u)=1 := by
      obtain ⟨m,rfl⟩ := hu
      have hp₁ := pent_double (2*m+1)
      have hp₂ : pent (2*m+1)=(2*m+1)*(3*m+2) := by nlinarith only [hp₁]
      rw [hp₂,pow_mul,hq,one_pow]
    have h := theta_iterate q x (3*u) u (poch_zero_three_blocks q e hq he)
    simp only [hm,one_pow,one_mul,hp,mul_one,hq,hsub] at h
    change T = _ + x^(3*u)*T at h
    let f := fun a : ℕ => q^(pent a)*x^(3*a)
    let g := fun a : ℕ => q^(pent a+2*a+1)*x^(3*a+2)
    have splitTerm (a : ℕ) :
        x^(3*a)*q^(pent a)*(1+q^(2*a+1)*x^2) = f a+g a := by
      simp only [f,g,pow_add]; ring
    simp_rw [splitTerm] at h
    rw [sum_add_distrib,←sum_range_reflect g u,←sum_add_distrib] at h
    have hsum : (1+x^(3*u))*T = ∑ a ∈ range u, (f a+g (u-1-a)) := by
      linear_combination h + (x^(3*u)*T)*h2
    calc
      _ = (1+x^(3*u))*T := (odd_left hu hq he).symm
      _ = _ := hsum
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a ha
        have ha' := mem_range.mp ha
        simp only [f,g,reflected_power hu hq ha',←mul_add]
        rw [show x^(3*a)+x^(3*(u-1-a)+2) = _ from paired_power hu he ha']
        split_ifs <;> ring
  intro u q e hu hq he
  have h := weighted_pentagonal hu hq he
  simpa only [gen,p_product,one_pow,mul_one,pent] using h

open Polynomial in
theorem pentagonal_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q : K}
    (hu : Odd u) (hq : q^u=1) :
    (∑ n ∈ range u, ∏ j ∈ range n, (1-q^(j+1))) = ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(a*(3*a+1)/2) else 0 := by
  classical
  let f : K[X] := X^3
  let i := AdjoinRoot.of f
  let e := AdjoinRoot.root f
  have cancel (v w : K) (H : e^2*i v=e^2*i w) : v=w := by
    have Z : AdjoinRoot.mk f (X^2*C v) = AdjoinRoot.mk f (X^2*C w) := by
      simpa only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using H
    have hcoeff := (Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp Z)) 2 (by decide)
    apply sub_eq_zero.mp
    simpa [coeff_mul_C,coeff_X_pow] using hcoeff
  have hinj : Function.Injective i := fun v w h => cancel v w (congrArg (e^2 * ·) h)
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom hinj 2
  have he : e^3=0 := by
    calc
      _ = AdjoinRoot.mk f f := by simp [f,e,map_pow]
      _ = 0 := AdjoinRoot.mk_self
  have hiq : (i q)^u=1 := by rw [←map_pow,hq,map_one]
  have h := weighted hu hiq he
  apply cancel
  simpa only [map_sum,map_prod,map_sub,map_one,map_pow,apply_ite,map_zero] using h

set_option maxHeartbeats 1800000 in
theorem endpoint {R : Type*} [CommRing R] [CharP R 2] :
    ∀ {u : ℕ} {q z : R}, Odd u → q^u=1 → z*q=1 →
    (∑ j ∈ range u, q^(j+1)*(∏ i ∈ range j, (1-q^(i+1)))^2) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(a*(3*a+1)/2) else 0 := by
  let poch (q a : R) : ℕ → R := Nat.rec (motive := fun _ => R) 1 (fun n r => r*(1-a*q^(n+1)))
  have p_zero (q a : R) : poch q a 0=1 := rfl
  have p_succ (q a : R) (n : ℕ) : poch q a (n+1)=poch q a n*(1-a*q^(n+1)) := rfl
  have p_product (q : R) (n : ℕ) : poch q 1 n = ∏ j ∈ range n, (1-q^(j+1)) := by
    induction n with
    | zero => simp [p_zero]
    | succ n ih => rw [p_succ,ih,one_mul,prod_range_succ]
  let basis (z y : R) : ℕ → R := Nat.rec (motive := fun _ => R) 1 (fun n r => r*(y-z^(n+1)))
  have b_zero (z y : R) : basis z y 0=1 := rfl
  have b_succ (z y : R) (n : ℕ) : basis z y (n+1)=basis z y n*(y-z^(n+1)) := rfl
  have shift_sum (f : ℕ → R) (N : ℕ) :
      (∑ n ∈ range N, f (n+1)) + f 0 = (∑ n ∈ range N, f n) + f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ f]; linear_combination ih
  let dual (N : ℕ) (z y : R) := ∑ n ∈ range N, basis z y n

  have basis_shift (z y : R) (n : ℕ) :
      basis z (z*y) (n+1) = (y-1) * z^(n+1) * basis z y n := by
    induction n with
    | zero => simp [b_zero,b_succ]; ring
    | succ n ih =>
      change basis z (z*y) (n+1) * (z*y-z^(n+1+1)) =
        (y-1)*z^(n+1+1)*(basis z y n*(y-z^(n+1)))
      rw [ih, pow_succ z (n+1)]
      ring

  have dual_difference (z y : R) (n : ℕ) :
      dual (n+1) z (z*y) = (y-1)^2*dual (n+1) z y + y-y*(y-1)*basis z y n := by
    have h : (∑ j ∈ range n, basis z (z*y) (j+1)) =
        (y-1)*(y * dual n z y - (∑ j ∈ range n, basis z y (j+1))) := by
      simp only [dual, mul_sum, ← sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [basis_shift, b_succ]
      ring
    have htel := shift_sum (basis z y) n
    rw [show basis z y 0 = 1 from rfl] at htel
    unfold dual at h ⊢
    rw [Finset.sum_range_succ' (basis z (z*y)), h, Finset.sum_range_succ]
    change _ + 1 = _
    linear_combination (1-y)*htel

  have basis_eq_zero_at {n j : ℕ} (z : R) (hj : 0 < j) (hjn : j ≤ n) :
      basis z (z^j) n = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hjn with h | h
      · simp [h, b_succ]
      · simp [b_succ, ih (by omega)]

  have dual_at_power {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1)
      (hqz : z*q=1) (i : ℕ) (hi : i < u) :
      dual u z (q^i) = q^(i+1) + (1-q^(i+1))^2 * dual u z (q^(i+1)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    have hzq : z*q^(i+1)=q^i := by rw [pow_succ']; calc
      z*(q*q^i) = (z*q)*q^i := by ring
      _ = _ := by rw [hqz, one_mul]
    have hv : q^(i+1)=z^(n-i) := by
      calc
        q^(i+1) = (z*q)^(n-i)*q^(i+1) := by simp [hqz]
        _ = z^(n-i)*q^(n-i+(i+1)) := by rw [mul_pow,pow_add]; ring
        _ = _ := by rw [show n-i+(i+1)=n+1 by omega,hq,mul_one]
    have h := dual_difference z (q^(i+1)) n
    rw [hzq] at h
    by_cases he : n = i
    · subst i; simpa [hq] using h
    · have hzero : basis z (q^(i+1)) n = 0 := by
        rw [hv]; exact basis_eq_zero_at z (by omega) (by omega)
      rw [hzero] at h
      linear_combination h

  have iterated_dual (q : R) (f : ℕ → R) (k : ℕ)
      (hf : ∀ j < k, f j = q^(j+1)+(1-q^(j+1))^2*f (j+1)) :
      f 0 = (∑ j ∈ range k, q^(j+1)*(poch q 1 j)^2) + (poch q 1 k)^2 * f k := by
    induction k with
    | zero => simp [p_zero]
    | succ k ih =>
      have h := ih (fun j hj => hf j (by omega))
      rw [hf k (by omega)] at h
      rw [Finset.sum_range_succ, p_succ, one_mul]
      linear_combination h

  have duality {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) (hqz : z*q=1) :
      dual u z 1 = ∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2 := by
    have h := iterated_dual q (fun i => dual u z (q^i)) u (dual_at_power hu hq hqz)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    simpa [p_zero,p_succ, hq] using h
  have basis_one (z : R) (n : ℕ) :
      basis z 1 n = poch z 1 n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [b_succ,p_succ,ih]
  intro u q z hu hq hzq
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  have hz : z^u=1 := by
    have h := congrArg (fun x : R => x^u) hzq
    simpa only [mul_pow,hq,mul_one,one_pow] using h
  have hd := duality hu' hq hzq
  simp only [dual,basis_one,p_product] at hd
  exact hd.symm.trans (pentagonal_identity hu hz)

-- Adapted from @IbnouT's site_row.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/mo-262380.R1.H1.R1.H2.lean#L479-L488 (via LTS Wiki)
theorem term_product {K : Type*} [Field K] [CharP K 2] (q : K) (n : ℕ) :
    (∏ j ∈ Icc 1 n, q*(1+q^j)^2) = q^n*(∏ i ∈ range n, (1-q^(i+1)))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),ih,pow_succ,prod_range_succ,CharTwo.sub_eq_add]
    ring

theorem block {M : Type*} [AddCommMonoid M] (m n : ℕ) (f : ℕ → M) :
    ∑ a ∈ range (n*m), f a =
      ∑ i ∈ range n, ∑ j ∈ range m, f (m*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,mul_comm n m]

/- Separate the critical pentagonal residue. A second, absent residue supplies
the missing value if the Frobenius orbit omits one of the p lifts. -/
set_option maxHeartbeats 4800000 in
theorem lift_descent {K : Type*} [Field K] [CharP K 2] {p n : ℕ} [Fact p.Prime] :
    let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
    ∀ {q : K}, p≠3 → Odd p → Odd n → IsPrimitiveRoot q (n*p) →
      (∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, q^(2^d)=q*(q^n)^a) →
      (Q q (n*p)=0 ∨ ∃ k : ℕ, k+1=n*p ∧ Q q k=0) → Q (q^(p^2)) n=0 := by
  intro Q
  let pent (a : ℕ) := a*(3*a+1)/2
  have pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h : pent (a+1) = pent a+3*a+2 := by
        unfold pent
        rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
        omega
      rw [h]
      nlinarith only [ih]
  let endSum (z : K) (n : ℕ) :=
    ∑ i ∈ range n, if i%2=(n-1)/2%2 then z^(pent i) else 0

  have sq_test {t j : ℕ} (hp : p≠3)
      (hj : p ∣ 6*j+1) (ht : (pent t : ZMod p) = pent j) :
      (t : ZMod p) = j := by
    have h₁ := congrArg (Nat.cast (R:=ZMod p)) (pent_double t)
    have h₂ := congrArg (Nat.cast (R:=ZMod p)) (pent_double j)
    have h₃ : (((6*j+1:ℕ):ZMod p))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hj
    push_cast at h₁ h₂ h₃
    have hn : (3:ZMod p) ≠ 0 := by
      rw [show (3:ZMod p)=↑(3:ℕ) by norm_num,ne_eq,ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 3)).mp h)
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply (mul_eq_zero.mp (show (3:ZMod p) * ((t:ZMod p)-j)^2=0 by
      linear_combination -h₁ + h₂ + 2*ht - ((t:ZMod p)-j)*h₃)).resolve_left hn

  have geom_zero {v : K} (hv : v^p=1) (hne : v ≠ 1) :
      ∑ j ∈ range p, v^j = 0 := by
    have h := geom_sum_mul v p
    rw [hv,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

  have cast_eq {v : K} (hv : IsPrimitiveRoot v p) (hv0 : v≠0) {a b : ℕ}
      (h : v^a=v^b) : (a:ZMod p) = b := by
    wlog ha : a ≤ b generalizing a b
    · exact (this h.symm (by omega)).symm
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add] at h
    have hc : v^c=1 := mul_left_cancel₀ (pow_ne_zero a hv0) (by rw [mul_one,←h])
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff c p).mpr ((hv.pow_eq_one_iff_dvd c).mp hc),add_zero]

  have ortho {v : K} (hv : IsPrimitiveRoot v p) (hv0 : v≠0)
      (hp : p≠3) {j k : ℕ} (hj : j<p) (hk : k<p)
      (hc : p ∣ 6*j+1) (i : ℕ) :
      (∑ a ∈ range p, (v^(pent (p*i+k)) / v^(pent j))^a) =
        if k=j then (p:K) else 0 := by
    have he : v^(pent (p*i+k))=v^(pent j) → k=j := by
      intro h
      have hu := sq_test hp hc (cast_eq hv hv0 h)
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add] at hu
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hu).eq_of_lt_of_lt hk hj
    split
    · rename_i h
      subst k
      have hh : v^(pent (p*i+j))=v^(pent j) := by
        have h1 := pent_double (p*i+j)
        have h2 := pent_double j
        have heq : 2*pent (p*i+j)=2*pent j + p*(i*(3*p*i+(6*j+1))) := by
          rw [h1,h2]
          ring
        have hd : p ∣ 2*pent (p*i+j)-2*pent j := by
          rw [heq,Nat.add_sub_cancel_left]
          exact dvd_mul_right _ _
        have htwo : Nat.Coprime p 2 :=
          (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr (by
            intro ht
            have hpp := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 2)).mp ht
            subst p
            omega)
        rw [←Nat.mul_sub] at hd
        have hle : pent j ≤ pent (p*i+j) := by have := Nat.zero_le (p*(i*(3*p*i+(6*j+1)))); omega
        have hdiv := htwo.dvd_of_dvd_mul_left hd
        exact (show v^(pent (p*i+j))=v^((pent (p*i+j)-pent j)+pent j) by rw [Nat.sub_add_cancel hle]).trans
          (by rw [pow_add,(hv.pow_eq_one_iff_dvd _).mpr hdiv,one_mul])
      simp [hh,pow_ne_zero _ hv0]
    · rename_i h
      apply geom_zero
      · rw [div_pow,←pow_mul,←pow_mul,mul_comm _ p,mul_comm (pent j) p,pow_mul,pow_mul,
          hv.pow_eq_one,one_pow,one_pow,div_one]
      · exact fun ha => h (he ((div_eq_one_iff_eq (pow_ne_zero _ hv0)).mp ha))

  have sqinj {a b : K} (h : a^2=b^2) : a=b := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [sub_sq,h,CharTwo.two_eq_zero (R:=K),zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero]

  have reverse {x : K} (hx : x^n=1) (hn : Odd n) :
      endSum x n = x * ∑ i ∈ range n,
        if i%2=(n-1)/2%2 then x^(pent i+2*i) else 0 := by
    obtain ⟨s,hs⟩ := hn
    unfold endSum
    rw [←sum_range_reflect,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show (n-1-i)%2=i%2 by omega]
    split
    · apply sqinj
      let t := n-1-i
      have he : n=t+1+i := by unfold t; omega
      have ha : (pent t)*2+n*(3*i+2) = (pent i+2*i+1)*2+n*(3*t) := by
        rw [he]
        nlinarith only [pent_double t,pent_double i]
      rw [←pow_succ',←pow_mul,←pow_mul]
      have heq := congrArg (fun a : ℕ => x^a) ha
      simpa only [pow_add x (pent t*2),pow_add x ((pent i+2*i+1)*2),pow_mul x n,hx,one_pow,mul_one] using heq
    · rw [mul_zero]

  have choose (hp : Odd p) (h3 : p≠3) :
      ∃ j l : ℕ, j<p ∧ j%2=(p-1)/2%2 ∧ (l=0 ∨ l=2) ∧ 6*j+1=p*(1+2*l) := by
    have h : ¬3 ∣ p := fun hd => h3
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (Fact.out : p.Prime)).mp hd).symm
    obtain ⟨a,ha⟩ := hp
    have hu : p=6*(p/6)+1 ∨ p=6*(p/6)+5 := by omega
    rcases hu with hu|hu
    · exact ⟨p/6,0,by omega,by omega,Or.inl rfl,by omega⟩
    · exact ⟨5*(p/6)+4,2,by omega,by omega,Or.inr rfl,by omega⟩

  have two_ne (ho : Odd p) : (2:ZMod p) ≠ 0 := by
    rw [show (2:ZMod p)=↑(2:ℕ) by norm_num,ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have hpp := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 2)).mp h
    obtain ⟨s,hs⟩ := ho
    omega

  have hole (hp : p≠3) (ho : Odd p) :
      ∃ i < p, ∀ t : ℕ, (pent t : ZMod p) ≠ ↑(2*i+1 : ℕ) := by
    let f : ZMod p → ZMod p := fun a => a*(3*a+1)
    have h3 : (3:ZMod p) ≠ 0 := by
      rw [show (3:ZMod p)=↑(3:ℕ) by norm_num,ne_eq,ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 3)).mp h)
    have hn : ¬ Function.Surjective f := by
      intro h
      have hi : Function.Injective f := Finite.injective_iff_surjective.mpr h
      have hv : f (-(3:ZMod p)⁻¹) = f 0 := by simp [f,h3]
      exact neg_ne_zero.mpr (inv_ne_zero h3) (hi hv)
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨a,ha⟩ := hn
    let u : ZMod p := (a/2-1)/2
    refine ⟨u.val,ZMod.val_lt u,?_⟩
    intro t ht
    have he := congrArg (Nat.cast (R:=ZMod p)) (pent_double t)
    rw [Nat.cast_mul,ht] at he
    push_cast at he
    rw [ZMod.natCast_zmod_val] at he
    apply ha (t:ZMod p)
    unfold f
    rw [←he]
    have h2 := two_ne ho
    unfold u
    field_simp
    ring

  have wave {v : K} (hv : IsPrimitiveRoot v p) (hv0 : v≠0) (z : K) {i r : ℕ}
      (hi : (i:ZMod p) ≠ r) :
      ∑ a ∈ range p, (z*v^a)^i / (v^r)^a = 0 := by
    have h : v^i / v^r ≠ 1 := by
      intro he
      exact hi (cast_eq hv hv0 ((div_eq_one_iff_eq (pow_ne_zero _ hv0)).mp he))
    have hg : (v^i/v^r)^p=1 := by
      rw [div_pow,←pow_mul v i,←pow_mul v r,mul_comm i p,mul_comm r p,pow_mul,pow_mul v p,
        hv.pow_eq_one,one_pow,one_pow,div_one]
    have ht := geom_zero hg h
    calc
      _ = z^i * ∑ a ∈ range p, (v^i/v^r)^a := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        rw [mul_pow,div_pow,←pow_mul v a,←pow_mul v i,mul_comm a i,mul_div_assoc]
      _ = 0 := by rw [ht,mul_zero]

  have empty_freq {v : K} (hv : IsPrimitiveRoot v p) (hv0 : v≠0)
      (z : K) {r : ℕ} (hi : ∀ t : ℕ, (pent t:ZMod p) ≠ r) (m : ℕ) :
      ∑ a ∈ range p, endSum (z*v^a) m / (v^r)^a = 0 := by
    simp only [endSum,sum_div]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    by_cases h : t%2=(m-1)/2%2
    · simp only [if_pos h]
      exact wave hv hv0 z (hi t)
    · simp [h]

  have cast_one {p : ℕ} (ho : Odd p) : (p:K)=1 := by
    obtain ⟨l,hl⟩ := ho
    rw [hl,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),
      zero_mul,zero_add]

  have const_freq {v : K} (hv : IsPrimitiveRoot v p) (hv0 : v≠0)
      (c : K) {r : ℕ} (hr : (0:ZMod p)≠r) :
      ∑ a ∈ range p, c / (v^r)^a = 0 := by
    have hh := wave hv hv0 (1:K) (i:=0) (r:=r) (by simpa only [Nat.cast_zero] using hr)
    simpa only [pow_zero,←mul_div_assoc,mul_one,mul_zero,mul_sum] using
      congrArg (fun t : K => c*t) hh

  have end_frob (z : K) (m d : ℕ) :
      endSum (z^(2^d)) m = (endSum z m)^(2^d) := by
    unfold endSum
    rw [sum_pow_char_pow]
    apply sum_congr rfl
    intro t _
    split
    · rw [←pow_mul,←pow_mul,mul_comm]
    · simp

  have isolate_linear {z : K} {j : ℕ} (hp : p≠3) (ho : Odd p)
      (hn : 0<n) (hz : IsPrimitiveRoot z (n*p)) (hj : j<p) (hc : p ∣ 6*j+1)
      (hs : ∀ a < p, endSum (z*(z^n)^a) (n*p)=endSum z (n*p)) :
      (∑ i ∈ range n,
         if (p*i+j)%2=(n*p-1)/2%2 then z^(pent (p*i+j)) else 0)=0 := by
    let v := z^n
    let m := n*p
    let f := fun t : ℕ => if t%2=(m-1)/2%2 then z^(pent t) else 0
    have hpos := (Fact.out : p.Prime).pos
    have hv : IsPrimitiveRoot v p := hz.pow (by positivity) rfl
    have hv0 : v ≠ 0 := by
      intro h
      have h1 := hv.pow_eq_one
      simp [h,hpos.ne'] at h1
    have hcrit : (0:ZMod p) ≠ pent j := by
      intro h
      have hj0 := sq_test (t:=0) hp hc (by simpa only [show pent 0=0 by rfl,Nat.cast_zero] using h)
      have h₃ : (((6*j+1:ℕ):ZMod p))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
      rw [Nat.cast_zero] at hj0
      push_cast at h₃
      rw [←hj0,mul_zero,zero_add] at h₃
      exact one_ne_zero h₃
    have ht (a : ℕ) (ha : a<p) :
        (∑ t ∈ range m, f t * (v^(pent t) / v^(pent j))^a)=endSum z m / (v^(pent j))^a := by
      have hsame : endSum (z*v^a) m = endSum z m := hs a ha
      rw [←hsame]
      unfold endSum
      rw [sum_div]
      apply sum_congr rfl
      intro t _
      dsimp only [f]
      split
      · rw [mul_pow,div_pow]
        have hu : (v^(pent t))^a = (v^a)^(pent t) := by rw [←pow_mul v (pent t) a,←pow_mul v a (pent t),mul_comm (pent t)]
        rw [hu]
        ring
      · simp
    have hh : (∑ t ∈ range m, f t * ∑ a ∈ range p, (v^(pent t)/v^(pent j))^a)=0 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_congr rfl (fun a ha => ht a (mem_range.mp ha))).trans
        (const_freq hv hv0 (endSum z m) hcrit)
    unfold m at hh
    rw [block p n] at hh
    have hc1 : (p:K)=1 := by
      obtain ⟨l,hl⟩ := ho
      rw [hl,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),
        zero_mul,zero_add]
    convert hh using 1
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single j]
    · rw [ortho hv hv0 hp hj hj hc,if_pos rfl,hc1,mul_one]
    · intro k hk hk'
      rw [ortho hv hv0 hp hj (mem_range.mp hk) hc,if_neg hk',mul_zero]
    · exact fun h => False.elim (h (mem_range.mpr hj))

  have reduce_linear {z : K} (hp : p≠3) (ho : Odd p)
      (hn : Odd n) (hz : IsPrimitiveRoot z (n*p))
      (hs : ∀ a < p, endSum (z*(z^n)^a) (n*p)=endSum z (n*p)) :
      endSum (z^(p^2)) n=0 := by
    obtain ⟨j,l,hj,hpar,hl,he⟩ := choose ho hp
    have hn0 : 0<n := by obtain ⟨s,hs⟩ := hn; omega
    have hpos := (Fact.out : p.Prime).pos
    have hz0 : z≠0 := by
      intro h
      have h1 := hz.pow_eq_one
      rw [h,zero_pow (by positivity : n*p≠0)] at h1
      exact zero_ne_one h1
    have h0 := isolate_linear hp ho hn0 hz hj ⟨_,he⟩ hs
    have hv (i : ℕ) : pent (p*i+j) = pent j+p^2*(pent i+l*i) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      rw [pent_double,mul_add 2 (pent j),pent_double]
      rw [show 2*(p^2*(pent i+l*i))=p^2*(2*pent i+2*l*i) by ring,pent_double]
      linear_combination p*i*he
    have hx : (z^(p^2))^n=1 := by rw [←pow_mul,show p^2*n=n*p*p by ring,pow_mul z (n*p),hz.pow_eq_one,one_pow]
    have hh :
        (∑ k ∈ range n, if k%2=(n-1)/2%2 then (z^(p^2))^(pent k+l*k) else 0) = 0 := by
      apply (mul_eq_zero.mp (show z^(pent j) * (∑ k ∈ range n,
        if k%2=(n-1)/2%2 then (z^(p^2))^(pent k+l*k) else 0) = 0 by
          apply Eq.trans _ h0
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          have hpar' : (p*i+j)%2=(n*p-1)/2%2 ↔ i%2=(n-1)/2%2 := by
            obtain ⟨a,ha⟩ := ho
            obtain ⟨b,hb⟩ := hn
            have he₀ : n*p = 4*(a*b)+2*(a+b)+1 := by rw [ha,hb]; ring
            have he₁ : p*i+j = 2*(a*i)+i+j := by rw [ha]; ring
            rw [he₀,he₁]
            omega
          simp only [hpar']
          split
          · rw [hv,pow_add z (pent j),pow_mul z (p^2)]
          · rw [mul_zero])).resolve_left (pow_ne_zero _ hz0)
    rcases hl with rfl | rfl
    · simpa only [zero_mul,add_zero,endSum] using hh
    · rw [reverse hx hn,hh,mul_zero]

  let almost (z : K) (p n : ℕ) : Prop :=
    ∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, z^(2^d)=z*(z^n)^a

  have fill {z : K} (hp : p≠3) (ho : Odd p)
      (hn : 0 < n) (hz : IsPrimitiveRoot z (n*p)) (ha : almost z p n)
      (hs : endSum z (n*p)=0 ∨ endSum z (n*p)=1) :
      ∀ a < p, endSum (z*(z^n)^a) (n*p)=endSum z (n*p) := by
    obtain ⟨b,hb,hb'⟩ := ha
    let v := z^n
    have hpos := (Fact.out : p.Prime).pos
    have hv : IsPrimitiveRoot v p := hz.pow (by positivity) rfl
    have hv0 := hv.ne_zero hpos.ne'
    obtain ⟨i,_,hc⟩ := hole hp ho
    let c := 2*i+1
    have hne : (0:ZMod p)≠c := by
      simpa only [show pent 0=0 by rfl,Nat.cast_zero,c] using hc 0
    let f := fun a => endSum (z*v^a) (n*p)-endSum z (n*p)
    have he (a : ℕ) (ha : a < p) (hne : a≠b) : f a=0 := by
      obtain ⟨d,hd⟩ := hb' a ha hne
      unfold f v
      rw [←hd,end_frob]
      rcases hs with h|h <;> simp [h]
    have hh : ∑ a ∈ range p, f a / (v^c)^a = 0 := by
      simp only [f,sub_div,sum_sub_distrib]
      rw [empty_freq hv hv0 z hc,const_freq hv hv0 _ hne,sub_self]
    rw [sum_eq_single b (fun a h h' => by rw [he a (mem_range.mp h) h',zero_div])
      (fun h => False.elim (h (mem_range.mpr hb)))] at hh
    intro a ha
    apply sub_eq_zero.mp
    change f a=0
    by_cases heq : a=b
    · subst a
      exact (div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero _ (pow_ne_zero _ hv0))
    · exact he a ha heq

  have end_eq {q : K} {m : ℕ} (hm : Odd m) (hq : q^m=1) (h0 : q≠0) :
      q * Q q m = endSum q⁻¹ m := by
    unfold Q endSum pent
    rw [←endpoint hm hq (inv_mul_cancel₀ h0)]
    simp_rw [term_product]
    simp only [mul_sum,←mul_assoc,←pow_succ' q]

  let t (q : K) (i : ℕ) := q^(i+1)*(∏ j ∈ range i, (1-q^(j+1)))^2

  have total (q : K) (k : ℕ) : q * Q q k = ∑ i ∈ range k, t q i := by
    unfold Q t
    simp_rw [term_product]
    simp only [mul_sum,←mul_assoc,←pow_succ' q]

  have last {q : K} (k : ℕ) (hm : Odd (k+1)) (hq : IsPrimitiveRoot q (k+1)) :
      t q k=1 := by
    unfold t
    rw [hq.pow_eq_one,hq.prod_one_sub_pow_eq_order,←Nat.cast_succ,cast_one hm,
      one_pow,one_mul]

  have near_one {q : K} {k m : ℕ} (hm : Odd m) (hq : IsPrimitiveRoot q m)
      (hk : k+1=m) (hs : Q q k=0) : endSum q⁻¹ m=1 := by
    subst m
    have h0 := hq.ne_zero (by omega)
    rw [←end_eq hm hq.pow_eq_one h0,total,sum_range_succ,←total,hs,
      mul_zero,zero_add,last k hm hq]

  have almost_lower {q : K} (hp : p≠3) (ho : Odd p)
      (hn : Odd n) (hq : IsPrimitiveRoot q (n*p)) (ha : almost q p n)
      (hs : Q q (n*p)=0 ∨ ∃ k : ℕ, k+1=n*p ∧ Q q k=0) :
      Q (q^(p^2)) n=0 := by
    have hpos := (Fact.out : p.Prime).pos
    have hn0 : 0<n := by obtain ⟨s,hs⟩ := hn; omega
    have hq0 := hq.ne_zero (by positivity)
    have hi : almost q⁻¹ p n := by
      obtain ⟨b,hb,hb'⟩ := ha
      refine ⟨b,hb,?_⟩
      intro a ha hne
      obtain ⟨d,hd⟩ := hb' a ha hne
      exact ⟨d,by rw [inv_pow,hd,mul_inv,inv_pow,inv_pow]⟩
    have hr : endSum ((q⁻¹)^(p^2)) n=0 := by
      apply reduce_linear hp ho hn hq.inv
      apply fill hp ho hn0 hq.inv hi
      rcases hs with hs|⟨k,hk,hs⟩
      · left
        rw [←end_eq (hn.mul ho) hq.pow_eq_one hq0,hs,mul_zero]
      · exact Or.inr (near_one (hn.mul ho) hq hk hs)
    have hx : (q^(p^2))^n=1 := by
      rw [←pow_mul,show p^2*n=n*p*p by ring,pow_mul q (n*p),hq.pow_eq_one,one_pow]
    have h0 := pow_ne_zero (p^2) hq0
    rw [inv_pow,←end_eq hn hx h0] at hr
    exact (mul_eq_zero.mp hr).resolve_left h0

  exact @almost_lower

theorem pent_value {K : Type*} [Field K] [CharP K 2] {q : K} {m : ℕ}
    (hm : Odd m) (hq : IsPrimitiveRoot q m) :
    q * (∑ n ∈ range m, ∏ j ∈ Icc 1 n, q*(1+q^j)^2) =
    ∑ a ∈ range m, if a%2=(m-1)/2%2 then (q⁻¹)^(a*(3*a+1)/2) else 0 := by
  have h0 : 0 < m := by obtain ⟨s,hs⟩ := hm; omega
  rw [←endpoint hm hq.pow_eq_one (inv_mul_cancel₀ (hq.ne_zero h0.ne'))]
  simp_rw [term_product]
  simp only [mul_sum,←mul_assoc,←pow_succ' q]

theorem one_short {K : Type*} [Field K] [CharP K 2] {q : K} {m k : ℕ}
    (hm : Odd m) (hq : IsPrimitiveRoot q m)
    (hk : k+1=m) (hs : (∑ n ∈ range k, ∏ j ∈ Icc 1 n, q*(1+q^j)^2)=0) :
    q * (∑ n ∈ range m, ∏ j ∈ Icc 1 n, q*(1+q^j)^2)=1 := by
  subst m
  have h1 : (↑(k+1):K)=1 := by
    obtain ⟨s,he⟩ := hm
    rw [he,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),
      zero_mul,zero_add]
  rw [sum_range_succ,hs,zero_add,term_product,←mul_assoc,←pow_succ',hq.pow_eq_one,
    hq.prod_one_sub_pow_eq_order,←Nat.cast_succ,h1,one_pow,one_mul]

set_option maxHeartbeats 2100000 in
theorem exclude_three {K : Type*} [Field K] [CharP K 2] {q : K} {m : ℕ}
    (hm : Odd m) (hq : IsPrimitiveRoot q m) :
    let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
    (Q q m=0 ∨ ∃ k : ℕ, k+1=m ∧ Q q k=0) → ∀ s : ℕ, m ≠ 3^(s+1) := by
  intro Q hb
  let pent (a : ℕ) := a*(3*a+1)/2
  have pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h : pent (a+1) = pent a+3*a+2 := by
        unfold pent
        rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
        omega
      rw [h]
      nlinarith only [ih]
  let endSum (z : K) (n : ℕ) :=
    ∑ i ∈ range n, if i%2=(n-1)/2%2 then z^(pent i) else 0
  have lift (r : ℕ) : ∃ u : ℕ, 4^(3^r)=1+3^(r+1)*(3*u+1) := by
    induction r with
    | zero => exact ⟨0,rfl⟩
    | succ r ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u+3^r*(3*u+1)^2+(3^r)^2*(3*u+1)^3,?_⟩
      rw [pow_succ 3 r,pow_mul,hu,pow_succ 3 (r+1),pow_succ 3 r]
      ring

  have cop (j a : ℕ) : Nat.Coprime (3^j) (3*a+1) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)

  have split_pent (j a : ℕ) : 3^j ∣ pent a ↔ 3^j ∣ a := by
    have h : Nat.Coprime (3^j) 2 := Nat.Coprime.pow_left j (by decide : Nat.Coprime 3 2)
    constructor
    · intro hd
      apply (cop j a).dvd_of_dvd_mul_right
      rw [←pent_double]
      exact dvd_mul_of_dvd_right hd _
    · intro hd
      apply h.dvd_of_dvd_mul_left
      rw [pent_double]
      exact dvd_mul_of_dvd_left hd _

  have proj3 {v : K} (hv : v^3=1) (hne : v≠1) : 1+v+v^2=0 := by
    apply (mul_eq_zero.mp (show (v-1)*(1+v+v^2)=0 by linear_combination hv)).resolve_left
    exact sub_ne_zero.mpr hne

  have trace_act {z : K} {s j r a : ℕ} (hz : ∀ t : ℕ, z^t=1 ↔ 3^s ∣ t)
      (hs : s=j+1+(r+1)) (ha : 3^j ∣ a) :
      let y := z^a
      let L := (4:ℕ)^(3^r)
      y+y^L+(y^L)^L = if 3^(j+1) ∣ a then y else 0 := by
    obtain ⟨u,hu⟩ := lift r
    let v := (z^a)^(3^(r+1)*(3*u+1))
    have hv : v^3=1 := by
      unfold v
      rw [←pow_mul,←pow_mul,hz,hs,pow_add,pow_succ 3 j]
      obtain ⟨b,hb⟩ := ha
      exact ⟨b*(3*u+1),by rw [hb]; ring⟩
    have he : v=1 ↔ 3^(j+1) ∣ a := by
      unfold v
      rw [←pow_mul,hz,hs,pow_add,
        show a*(3^(r+1)*(3*u+1))=(a*(3*u+1))*3^(r+1) by ring,
        Nat.mul_dvd_mul_iff_right (by positivity : 0 < 3^(r+1))]
      exact ⟨(cop _ _).dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
    have hvl : v^(4^(3^r))=v := by
      rw [hu,pow_add,pow_one,pow_succ 3 r,show 3^r*3*(3*u+1)=3*(3^r*(3*u+1)) by ring,
        pow_mul v 3,hv,one_pow,mul_one]
    have hy : (z^a)^(4^(3^r))=z^a*v := by rw [hu,pow_add,pow_one]
    dsimp only
    rw [hy,mul_pow,hy,hvl]
    split
    · rename_i h
      rw [he.mpr h,mul_one,mul_one,CharTwo.add_self_eq_zero,zero_add]
    · rename_i h
      linear_combination z^a * proj3 hv (mt he.mp h)

  let layer (z : K) (s j : ℕ) :=
    ∑ a ∈ range (3^s), if a%2=(3^s-1)/2%2 ∧ 3^j ∣ a then z^(pent a) else 0

  have layer_step {z : K} {s j r : ℕ} (hz : ∀ t : ℕ, z^t=1 ↔ 3^s ∣ t)
      (hs : s=j+1+(r+1)) :
      let L := (4:ℕ)^(3^r)
      layer z s j + layer z s j ^ L + (layer z s j ^ L)^L = layer z s (j+1) := by
    have hL : (4:ℕ)^(3^r)=2^(2*3^r) := by rw [pow_mul]; rfl
    dsimp only
    simp only [hL,layer,sum_pow_char_pow,←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split
    · rename_i h
      have he := trace_act hz hs ((split_pent j a).mpr h.2)
      dsimp only at he
      simp only [hL,split_pent] at he
      simpa only [h.1,true_and] using he
    · rename_i h
      have hv : ¬(a%2=(3^s-1)/2%2 ∧ 3^(j+1) ∣ a) :=
        fun ht => h ⟨ht.1,dvd_trans (pow_dvd_pow 3 (Nat.le_succ j)) ht.2⟩
      simp [hv]

  have filter_all {z : K} {s : ℕ} (hz : ∀ t : ℕ, z^t=1 ↔ 3^(s+1) ∣ t)
      (h0 : layer z (s+1) 0 = 0) : layer z (s+1) s = 0 := by
    suffices hh : ∀ j ≤ s, layer z (s+1) j = 0 from hh s le_rfl
    intro j hj
    induction j with
    | zero => exact h0
    | succ j ih =>
      have he := layer_step (r:=s-(j+1)) (j:=j) hz (by omega)
      dsimp only at he
      rw [←he,ih (by omega)]
      simp

  have triple (f : ℕ → K) {n : ℕ} (hn : 0<n) :
      (∑ a ∈ range (n*3), if n ∣ a then f a else 0) = f 0 + f n + f (n*2) := by
    have part (k : ℕ) :
        (∑ a ∈ range n, if n ∣ n*k+a then f (n*k+a) else 0) = f (n*k) := by
      rw [sum_eq_single 0]
      · simp
      · intro i hi hne
        have he : ¬n ∣ n*k+i := by
          intro hd
          have hv := (Nat.dvd_add_right (dvd_mul_right n k)).mp hd
          exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (mem_range.mp hi)) hv
        exact if_neg he
      · simp [hn]
    have e0 := part 0
    have e1 := part 1
    have e2 := part 2
    simp only [mul_zero,zero_add,mul_one,mul_two] at e0 e1 e2
    rw [show n*3=n+n+n by omega,sum_range_add,sum_range_add,e0,e1,e2,mul_two]

  have last_ne {z : K} {s : ℕ}
      (hz : ∀ t : ℕ, z^t=1 ↔ 3^(s+1) ∣ t) : layer z (s+1) s ≠ 0 := by
    have hn : 0<(3:ℕ)^s := by positivity
    have ho : (3:ℕ)^s%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    have hp : z^(pent (3^s*2)) ≠ 1 := by
      rw [ne_eq,hz,split_pent,pow_succ,Nat.mul_dvd_mul_iff_left hn]
      omega
    have hnz : z≠0 := by
      intro hx
      have ha := (hz (3^(s+1))).mpr (dvd_refl _)
      simp [hx] at ha
    unfold layer
    rw [pow_succ]
    simp only [and_comm (a:=_ % 2 = _),ite_and]
    rw [triple _ hn]
    by_cases hb : (3^s*3-1)/2%2=0
    · simp only [hb,ho,show 3^s*2%2=0 by omega,if_true,show (0:ℕ)%2=0 by rfl,
        if_neg (show (1:ℕ)≠0 by decide),add_zero,show pent 0=0 by rfl,pow_zero]
      intro he
      apply hp
      linear_combination he - CharTwo.two_eq_zero (R:=K)
    · have hu : (3^s*3-1)/2%2=1 := by omega
      simp [hu,ho,show 3^s*2%2=0 by omega,hnz]

  have last_not_one {z : K} {s : ℕ}
      (hz : ∀ t : ℕ, z^t=1 ↔ 3^(s+1) ∣ t) : layer z (s+1) s ≠ 1 := by
    have hn : 0<(3:ℕ)^s := by positivity
    have ho : (3:ℕ)^s%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    have hp : z^(pent (3^s)) ≠ 1 := by
      rw [ne_eq,hz,split_pent,pow_succ]
      exact Nat.not_dvd_of_pos_of_lt hn (by omega)
    have hnz : z ≠ 0 := by
      intro h
      have ha := (hz (3^(s+1))).mpr (dvd_refl _)
      simp [h] at ha
    unfold layer
    rw [pow_succ]
    simp only [and_comm (a:=_ % 2 = _),ite_and]
    rw [triple _ hn]
    by_cases hb : (3^s*3-1)/2%2=0
    · simp [hb,ho,show 3^s*2%2=0 by omega,show pent 0=0 by rfl,hnz]
    · have hu : (3^s*3-1)/2%2=1 := by omega
      simpa only [hu,ho,show 3^s*2%2=0 by omega,show (0:ℕ)%2=0 by rfl,
        if_neg (show (0:ℕ)≠1 by decide),if_true,zero_add,add_zero] using hp

  have no_one {z : K} {s : ℕ} (hz : IsPrimitiveRoot z (3^(s+1))) :
      endSum z (3^(s+1)) ≠ 1 := by
    intro he
    have hv := hz.pow_eq_one_iff_dvd
    apply last_not_one hv
    suffices hh : ∀ j ≤ s, layer z (s+1) j = 1 from hh s le_rfl
    intro j hj
    induction j with
    | zero => simpa only [layer,pow_zero,one_dvd,and_true,endSum] using he
    | succ j ih =>
      have ht := layer_step (r:=s-(j+1)) (j:=j) hv (by omega)
      dsimp only at ht
      rw [←ht,ih (by omega),one_pow,one_pow,CharTwo.add_self_eq_zero,zero_add]
  have he : q * Q q m = endSum q⁻¹ m := pent_value hm hq
  intro s h
  subst m
  rcases hb with h|⟨j,hj,h⟩
  · rw [h,mul_zero] at he
    have hz := hq.inv.pow_eq_one_iff_dvd
    apply last_ne hz
    apply filter_all hz
    simpa only [layer,pow_zero,one_dvd,and_true,endSum] using he.symm
  · apply no_one hq.inv
    rw [←he]
    exact one_short hm hq hj h

section
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

theorem ord_ge {u e : ℕ} (hu : u≠0) (hd : p^e ∣ u) : e ≤ padicValNat p u := by
  obtain ⟨k,hk⟩ := hd
  have hp := (Fact.out : p.Prime).one_lt
  have hk0 : k≠0 := by intro h; rw [hk,h,mul_zero] at hu; exact hu rfl
  rw [hk,padicValNat.mul (by positivity) hk0,padicValNat.pow,padicValNat.self hp,mul_one]
  omega

theorem level (ho : Odd p) (hw : ¬ p^2 ∣ 2^(p-1)-1) (s : ℕ) :
    let g := 2^((p-1)*p^s)
    p^(s+1) ∣ g-1 ∧ ¬p^(s+2) ∣ g-1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have h2 : ¬p ∣ 2 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 2)).mp h
    obtain ⟨l,hl⟩ := ho
    omega
  have ht : (2:ZMod p) ≠ 0 := by
    rw [show (2:ZMod p)=↑(2:ℕ) by norm_num,ne_eq,ZMod.natCast_eq_zero_iff]
    exact h2
  have hc : (2:ℕ)^(p-1) ≡ 1 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact ZMod.pow_card_sub_one_eq_one ht
  have hy : p ∣ 2^(p-1)-1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change (2:ℕ)^(p-1)%p=1%p at hc
    have hu := Nat.mod_add_div ((2:ℕ)^(p-1)) p
    rw [hc,Nat.mod_eq_of_lt hp] at hu
    rw [show 2^(p-1)-1=p*(2^(p-1)/p) by omega,Nat.mul_mod_right]
  have h1 : 1 < (2:ℕ)^(p-1) := one_lt_pow₀ (by decide) (by omega)
  have hval : padicValNat p (2^(p-1)-1) = 1 := by
    have hlo := ord_ge (show 2^(p-1)-1≠0 by omega) (show p^1 ∣ 2^(p-1)-1 by rwa [pow_one])
    have hhi : ¬2 ≤ padicValNat p (2^(p-1)-1) := fun h =>
      hw (dvd_trans (pow_dvd_pow p h) pow_padicValNat_dvd)
    omega
  have hn : ¬p ∣ 2^(p-1) := fun h => h2 ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  have he := padicValNat.pow_sub_pow ho h1 hy hn (show p^s≠0 by positivity)
  rw [one_pow,hval,padicValNat.pow,padicValNat.self hp,mul_one,add_comm 1 s] at he
  dsimp only
  rw [pow_mul]
  refine ⟨by rw [←he]; exact pow_padicValNat_dvd,?_⟩
  intro hd
  have hg := one_lt_pow₀ h1 (show p^s≠0 by positivity)
  have hh := ord_ge (show (2^(p-1))^(p^s)-1≠0 by omega) hd
  omega

theorem shift {s : ℕ} {q : K} (ho : Odd p) (hw : ¬p^2 ∣ 2^(p-1)-1)
    (hq : IsPrimitiveRoot q (p^(s+2))) :
    ∃ d : ℕ, (q^p)^(2^d)=q^p ∧ q^(2^d)≠q := by
  obtain ⟨hd,hne⟩ := level ho hw s
  have hp := (Fact.out : p.Prime).pos
  let d := (p-1)*p^s
  have hq0 := hq.ne_zero (by positivity)
  have hf : IsPrimitiveRoot (q^p) (p^(s+1)) := hq.pow (by positivity) (pow_succ' p (s+1))
  have hu : 0 < (2:ℕ)^d := by positivity
  refine ⟨d,?_,?_⟩
  · have he := (hf.pow_eq_one_iff_dvd _).mpr hd
    change (q^p)^(2^d-1)=1 at he
    rw [←Nat.sub_add_cancel hu,pow_succ,he,one_mul]
  · intro h
    apply hne
    apply (hq.pow_eq_one_iff_dvd _).mp
    change q^(2^d-1)=1
    apply mul_left_cancel₀ hq0
    rw [←pow_succ',Nat.sub_add_cancel hu,h,mul_one]

theorem cover {q : K} {n : ℕ} {d : ℕ} (hq : IsPrimitiveRoot q (p*n*p))
    (hn : 0<n) (hf : (q^p)^(2^d)=q^p) (he : q^(2^d)≠q) :
    ∀ a < p, ∃ j : ℕ, q^(2^j)=q*(q^(p*n))^a := by
  have hpos := (Fact.out : p.Prime).pos
  have hq0 : q≠0 := by
    intro h
    have h1 := hq.pow_eq_one
    rw [h,zero_pow (by positivity : p*n*p≠0)] at h1
    exact zero_ne_one h1
  let u := q^(2^d)/q
  have hu : u^p=1 := by
    rw [show u=q^(2^d)/q from rfl,div_pow,←pow_mul,mul_comm _ p,pow_mul,hf,
      div_self (pow_ne_zero _ hq0)]
  have hne : u≠1 := mt (div_eq_one_iff_eq hq0).mp he
  have hw : IsPrimitiveRoot (q^(p*n)) p := hq.pow (by positivity) rfl
  have hp : IsPrimitiveRoot u p := by
    obtain ⟨r,_,hr'⟩ := hw.eq_pow_of_pow_eq_one hu
    rw [←hr']
    apply hw.pow_of_coprime
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    intro hd
    exact hne (hr'.symm.trans ((hw.pow_eq_one_iff_dvd r).mpr hd))
  have hfu : u^(2^d)=u := by
    obtain ⟨r,_,hr⟩ := hw.eq_pow_of_pow_eq_one hu
    have hfw : (q^(p*n))^(2^d)=q^(p*n) := by
      rw [pow_mul q p n,←pow_mul (q^p) n,mul_comm n,pow_mul,hf]
    rw [←hr,←pow_mul _ r,mul_comm r,pow_mul,hfw]
  have iter (i : ℕ) : q^(2^(d*i))=q*u^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,pow_mul,ih,mul_pow,←pow_mul,mul_comm i,pow_mul u,hfu,
        show q^(2^d)=q*u by unfold u; field_simp,pow_succ]
      ring
  intro a _
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (show ((q^(p*n))^a)^p=1 by
    rw [←pow_mul (q^(p*n)),mul_comm a,pow_mul,hw.pow_eq_one,one_pow])
  exact ⟨d*i,by rw [iter,hi]⟩

theorem almost_prime {q : K} (hq : IsPrimitiveRoot q p) (hb : ∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a) :
    ∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, q^(2^d)=q*(q^1)^a := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨p-1,by omega,?_⟩
  intro a ha hne
  obtain ⟨d,hd⟩ := hb (a+1) (by omega) (by omega)
  refine ⟨d,?_⟩
  have he := Nat.mod_add_div (2^d) p
  rw [hd] at he
  calc
    _ = q^(a+1+p*(2^d/p)) := by rw [he]
    _ = _ := by rw [pow_add,pow_mul q p,hq.pow_eq_one,one_pow,mul_one,pow_succ',pow_one]

variable [CharP K 2]

theorem truncate {m j : ℕ} {q : K} (hm : 0 < m) (hq : q^m=1) (hj : m ≤ j) :
    let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
    Q q j=Q q m := by
  intro Q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold Q
  rw [sum_range_add]
  have h (i : ℕ) : (∏ b ∈ Icc 1 (m+i), q*(1+q^b)^2)=0 := by
    apply prod_eq_zero (mem_Icc.mpr ⟨hm,Nat.le_add_right m i⟩)
    rw [hq,one_add_one_eq_two,CharTwo.two_eq_zero (R:=K)]
    ring
  simp only [h,sum_const_zero,add_zero]

theorem prime_case {q : K} (hp : p≠3) (ho : Odd p) (hq : IsPrimitiveRoot q p) :
    let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
    (Q q p=0 ∨ ∃ k : ℕ, k+1=p ∧ Q q k=0) →
    ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a) := by
  intro Q hs hb
  have ha := almost_prime hq hb
  have hq' : IsPrimitiveRoot q (1*p) := by simpa using hq
  have he := lift_descent hp ho (by decide : Odd (1:ℕ)) hq' ha (by simpa only [one_mul] using hs)
  simp at he

set_option maxHeartbeats 1200000 in
theorem tower :
    let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
    ∀ {q : K} {s : ℕ}, p≠3 → Odd p → IsPrimitiveRoot q (p^(s+1)) →
      (Q q (p^(s+1))=0 ∨ ∃ k : ℕ, k+1=p^(s+1) ∧ Q q k=0) →
      p^2 ∣ 2^(p-1)-1 ∨ (Odd (s+1) ∧ ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a)) := by
  intro Q

  let boundary (q : K) (m : ℕ) : Prop :=
    Q q m=0 ∨ ∃ k : ℕ, k+1=m ∧ Q q k=0

  have down {s : ℕ} {q : K} (h3 : p≠3) (ho : Odd p) (hw : ¬p^2 ∣ 2^(p-1)-1)
      (hq : IsPrimitiveRoot q (p^(s+2))) (hb : boundary q (p^(s+2))) :
      Q (q^(p^2)) (p^s) = 0 := by
    obtain ⟨d,hf,hne⟩ := shift ho hw hq
    have hp := (Fact.out : p.Prime).pos
    rw [show p^(s+2)=p*p^s*p by ring] at hq hb
    have hn : Odd (p^s) := ho.pow
    have horb := cover hq (by positivity) hf hne
    have ha : ∃ b < p, ∀ a < p, a ≠ b → ∃ j : ℕ, q^(2^j)=q*(q^(p*p^s))^a :=
      ⟨0,hp,fun a ha _ => horb a ha⟩
    have he : Q (q^(p^2)) (p*p^s)=0 := lift_descent h3 ho (ho.mul hn) hq ha hb
    have hz : (q^(p^2))^(p^s)=1 := by
      rw [←pow_mul,show p^2*p^s=p*p^s*p by ring,hq.pow_eq_one]
    exact (truncate (by positivity) hz (by simpa using Nat.mul_le_mul_right (p^s) hp)).symm.trans he

  have to_base {q : K} {s : ℕ} (h3 : p≠3) (ho : Odd p) (hw : ¬p^2 ∣ 2^(p-1)-1)
      (hq : IsPrimitiveRoot q (p^(s+1))) (hb : boundary q (p^(s+1))) :
      Odd (s+1) ∧ ∃ y : K, IsPrimitiveRoot y p ∧ boundary y p := by
    have hp := (Fact.out : p.Prime).pos
    induction s using Nat.strong_induction_on generalizing q with
    | h s ih =>
      rcases s with _|(_|s)
      · rw [Nat.zero_add,pow_one] at hq hb
        exact ⟨by decide,q,hq,hb⟩
      · have he := down (s:=0) h3 ho hw hq hb
        simp [Q] at he
      · have he := down (s:=s+1) h3 ho hw hq hb
        have hy : IsPrimitiveRoot (q^(p^2)) (p^(s+1)) := hq.pow (by positivity) (by ring)
        obtain ⟨⟨j,hj⟩,ha⟩ := ih s (by omega) hy (Or.inl he)
        exact ⟨⟨j+1,by omega⟩,ha⟩

  have obstruction {q : K} {s : ℕ} (h3 : p≠3) (ho : Odd p)
      (hq : IsPrimitiveRoot q (p^(s+1))) (hb : boundary q (p^(s+1))) :
      p^2 ∣ 2^(p-1)-1 ∨ (Odd (s+1) ∧ ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a)) := by
    by_cases hw : p^2 ∣ 2^(p-1)-1
    · exact Or.inl hw
    obtain ⟨he,y,hy,hb'⟩ := to_base h3 ho hw hq hb
    exact Or.inr ⟨he,fun h => prime_case h3 ho hy hb' h⟩

  exact @obstruction
end

set_option maxHeartbeats 3300000 in
theorem gauss_obstruction {K : Type*} [Field K] [CharP K 2] {m : ℕ} :
    ∀ {q : K}, Odd m → ¬3 ∣ m → q^m=1 →
      (∑ i ∈ range m, ∏ j ∈ Icc 1 i, q*(1+q^j)^2)=0 →
      ∀ d : ℕ, Odd d → q^(4^d)≠q := by
  let pent (a : ℕ) := a*(3*a+1)/2
  have pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h : pent (a+1) = pent a+3*a+2 := by
        unfold pent
        rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
        omega
      rw [h]
      nlinarith only [ih]
  have same_square {x : K} {i j : ℕ} (h : x^i=x^j) : x^(i^2)=x^(j^2) := by
    rw [sq,sq,pow_mul,h,←pow_mul,mul_comm j i,pow_mul,h,pow_mul]

  have opposite {x : K} {i j : ℕ} (h : x^(i+j)=1) : x^(i^2)=x^(j^2) := by
    have hi : x^(i^2)*x^(i*j)=1 := by
      rw [←pow_add,sq,←mul_add,mul_comm i (i+j),pow_mul,h,one_pow]
    have hj : x^(j^2)*x^(i*j)=1 := by
      rw [←pow_add,sq,←add_mul, add_comm j i,pow_mul,h,one_pow]
    calc
      _ = x^(i^2)*(x^(j^2)*x^(i*j)) := by rw [hj,mul_one]
      _ = x^(j^2)*(x^(i^2)*x^(i*j)) := by ring
      _ = _ := by rw [hi,mul_one]

  let centered (x : K) (c a : ℕ) :=
    if a%2=c%2 then x^((6*((a-c)+(c-a)))^2) else 0

  have reindex {x : K} (hm : Odd m) (h3 : ¬3 ∣ m) (hx : x^m=1) :
      (∑ a ∈ range m, if a%2=(m-1)/2%2 then x^((6*a+1)^2) else 0) =
        ∑ a ∈ range m, centered x (m/6) a := by
    obtain ⟨l,hl⟩ := hm
    by_cases hv : m=6*(m/6)+1
    · apply sum_congr rfl
      intro a ha
      unfold centered
      rw [show (m-1)/2%2=m/6%2 by omega]
      split
      · by_cases hc : m/6 ≤ a
        · apply same_square
          rw [show 6*a+1=6*((a-m/6)+(m/6-a))+m by omega, pow_add,hx,mul_one]
        · apply opposite
          rw [show 6*a+1+6*((a-m/6)+(m/6-a))=m by omega, hx]
      · rfl
    · have hv' : m=6*(m/6)+5 := by omega
      rw [←sum_range_reflect]
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      unfold centered
      rw [show (m-1-a)%2=a%2 by omega,show (m-1)/2%2=m/6%2 by omega]
      split
      · by_cases hc : m/6 ≤ a
        · apply opposite
          rw [show 6*(m-1-a)+1+6*((a-m/6)+(m/6-a))=m*5 by omega,
            pow_mul,hx,one_pow]
        · apply same_square
          rw [show 6*(m-1-a)+1=6*((a-m/6)+(m/6-a))+m*5 by omega,
            pow_add,pow_mul x m,hx,one_pow,mul_one]
      · rfl

  have center_cancel (x : K) (c : ℕ) :
      (∑ a ∈ range (2*c+1), centered x c a) = 1 := by
    rw [show 2*c+1=(c+1)+c by omega, sum_range_add, sum_range_succ,
      ←sum_range_reflect (centered x c) c]
    have he : (∑ a ∈ range c, centered x c (c-1-a)) =
        ∑ a ∈ range c, centered x c (c+1+a) := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      unfold centered
      rw [show (c-1-a)%2=(c+1+a)%2 by omega,
        show (c-1-a-c)+(c-(c-1-a))=(c+1+a-c)+(c-(c+1+a)) by omega]
    rw [he,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    simp [centered]

  have tails {x : K} (hm : Odd m) (hx : x^m=1) :
      (∑ a ∈ range m, centered x (m/6) a) =
        1 + ∑ i ∈ range (m/2-m/6), x^((6*(m/6+1+i))^2) := by
    obtain ⟨l,hl⟩ := hm
    let c := m/6
    let n := m/2-c
    have he : m=(2*c+1)+(n+n) := by dsimp [n,c]; omega
    change (∑ a ∈ range m, centered x c a) =
      1 + ∑ i ∈ range n, x^((6*(c+1+i))^2)
    rw [he, sum_range_add, center_cancel, sum_range_add,
      ←sum_range_reflect (fun i => centered x c (2*c+1+(n+i))) n,
      ←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    let j := 2*c+1+i
    let t := 2*c+1+(n+(n-1-i))
    have hj : c≤j := by dsimp [j]; omega
    have ht : c≤t := by dsimp [t]; omega
    have hjt : j+t=2*c+m := by dsimp [j,t]; omega
    have hv : x^((6*((t-c)+(c-t)))^2)=x^((6*(c+1+i))^2) := by
      apply opposite
      rw [show 6*((t-c)+(c-t))+6*(c+1+i)=m*6 by dsimp [t,n,c]; omega,pow_mul,hx,one_pow]
    change centered x c j + centered x c t = _
    unfold centered
    rw [hv,show (j-c)+(c-j)=c+1+i by dsimp [j]; omega]
    split_ifs <;> first | omega | rw [zero_add] | rw [add_zero]

  let band (x : K) (m : ℕ) := ∑ i ∈ range (m/2-m/3), x^((3*(m/3+1+i))^2)

  have middle {x : K} (hm : Odd m) (h3 : ¬3 ∣ m) (hx : x^m=1) :
      (∑ i ∈ range (m/3-m/6), x^((6*(m/6+1+i))^2)) = band x m := by
    obtain ⟨l,hl⟩ := hm
    let r := fun i : ℕ => m/6+1+i
    let f := fun i : ℕ => (if 4*r i ≤ m then 2*r i else m-2*r i)-(m/3+1)
    unfold band
    apply sum_bij (fun i _ => f i)
    · intro i hi
      simp only [mem_range] at *
      dsimp [f,r]
      split <;> omega
    · intro i hi j hj h
      simp only [mem_range] at hi hj
      dsimp [f,r] at h
      split_ifs at h <;> omega
    · intro j hj
      have hj' := mem_range.mp hj
      by_cases h : (m/3+1+j)%2=0
      · refine ⟨(m/3+1+j)/2-(m/6+1), mem_range.mpr (by omega), ?_⟩
        dsimp [f,r]
        split <;> omega
      · refine ⟨(m-(m/3+1+j))/2-(m/6+1), mem_range.mpr (by omega), ?_⟩
        dsimp [f,r]
        split <;> omega
    · intro i hi
      have hi' := mem_range.mp hi
      dsimp [f,r]
      split
      · congr 2
        omega
      · apply opposite
        rw [show 6*(m/6+1+i)+3*(m/3+1+(m-2*(m/6+1+i)-(m/3+1)))=m*3 by omega,
          pow_mul,hx,one_pow]

  have band_sum {x : K} (hm : Odd m) (h3 : ¬3 ∣ m) (hx : x^m=1) :
      (∑ a ∈ range m, if a%2=(m-1)/2%2 then x^((6*a+1)^2) else 0) =
        1 + band x m + (band x m)^4 := by
    rw [reindex hm h3 hx,tails hm hx]
    have split : m/2 - m/6 = (m/3-m/6)+(m/2-m/3) := by omega
    rw [split, sum_range_add, middle hm h3 hx, ←add_assoc]
    congr 1
    unfold band
    rw [show 4=2^2 by decide, sum_pow_char_pow]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul,show 2^2=4 by decide,show m/6+1+(m/3-m/6+i)=m/3+1+i by omega]
    congr 1
    ring

  have nonzero {B : K} {d : ℕ} (hd : Odd d) (hB : B^(4^d)=B) :
      1+B+B^4 ≠ 0 := by
    intro h
    have h4 : B^4=1+B := by
      linear_combination h - (1+B)*CharTwo.two_eq_zero (R:=K)
    have h16 : B^16=B := by
      rw [show 16=4*4 by decide,pow_mul,h4]
      linear_combination h4 + (1+2*B+3*B^2+2*B^3)*CharTwo.two_eq_zero (R:=K)
    obtain ⟨n,rfl⟩ := hd
    have he (n : ℕ) : B^(16^n)=B := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,pow_mul,ih,h16]
    rw [pow_succ,pow_mul (4:ℕ) 2 n,show (4:ℕ)^2=16 by decide,pow_mul,he,h4] at hB
    exact one_ne_zero (show (1:K)=0 by linear_combination hB)

  have combined {q x : K} {d : ℕ} (hm : Odd m) (h3 : ¬3 ∣ m) (hx : x^m=1)
      (hq : q^m=1) (hzq : x^24*q=1) (hd : Odd d) (hf : x^(4^d)=x) :
      (∑ j ∈ range m, q^(j+1)*(∏ i ∈ range j, (1-q^(i+1)))^2) ≠ 0 := by
    have e : x * (∑ j ∈ range m, q^(j+1)*(∏ i ∈ range j, (1-q^(i+1)))^2) =
        1 + band x m + (band x m)^4 := by
      rw [endpoint hm hq hzq, ←band_sum hm h3 hx, mul_sum]
      apply sum_congr rfl
      intro i _
      split
      · rw [←pow_mul, ←pow_succ']
        congr 1
        have hh : 2 * (i*(3*i+1)/2) = i*(3*i+1) := pent_double i
        nlinarith only [hh]
      · rw [mul_zero]
    have eh : (band x m)^(4^d) = band x m := by
      unfold band
      rw [show (4:ℕ)^d=2^(2*d) by rw [pow_mul]; rfl, sum_pow_char_pow]
      apply sum_congr rfl
      intro i _
      rw [←pow_mul,mul_comm _ (2^(2*d)),pow_mul,show (2:ℕ)^(2*d)=4^d by rw [pow_mul]; rfl,hf]
    intro h
    rw [h,mul_zero] at e
    exact nonzero hd eh e.symm

  have invertible (hm : Odd m) (h3 : ¬3 ∣ m) : ∃ b : ℕ, 24*b+1=m*m := by
    obtain ⟨l,hl⟩ := hm
    let s := m/12
    have t : m=12*s+1 ∨ m=12*s+5 ∨ m=12*s+7 ∨ m=12*s+11 := by dsimp [s]; omega
    rcases t with t | t | t | t
    · exact ⟨6*s^2+s, by rw [t]; ring⟩
    · exact ⟨6*s^2+5*s+1, by rw [t]; ring⟩
    · exact ⟨6*s^2+7*s+2, by rw [t]; ring⟩
    · exact ⟨6*s^2+11*s+5, by rw [t]; ring⟩
  intro q hm h3 hq hs d hd hf
  obtain ⟨b,hb⟩ := invertible hm h3
  have hi : (q^b)^24*q=1 := by
    rw [←pow_mul, ←pow_succ, mul_comm b 24,hb,pow_mul,hq,one_pow]
  have hx : (q^b)^m=1 := by rw [←pow_mul,mul_comm,pow_mul,hq,one_pow]
  have he : (q^b)^(4^d)=q^b := by rw [←pow_mul, mul_comm,pow_mul,hf]
  apply combined hm h3 hx hq hi hd he
  have hv := congrArg (q * ·) hs
  simp_rw [term_product] at hv
  simpa only [mul_sum,←mul_assoc,←pow_succ' q,mul_zero] using hv

open Polynomial
/-- The quadratic defect of substitution of X² into an integral polynomial. -/
theorem defect (P : ℤ[X]) : ∃ D : ℤ[X], P.comp (X^2) = P^2 - 2*D := by
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨c,h⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self a)
    refine ⟨C c, ?_⟩
    have s := congrArg (C : ℤ →+* ℤ[X]) h
    simp only [_root_.map_mul, _root_.map_sub, _root_.map_one, _root_.map_ofNat] at s
    rw [C_comp]
    linear_combination -s
  | add P U hP hU =>
    obtain ⟨D,hD⟩ := hP
    obtain ⟨E,hE⟩ := hU
    exact ⟨D + E + P*U, by rw [add_comp,hD,hE]; ring⟩
  | monomial n a ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D*X^2, ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comp, hD, X_comp]
    ring

set_option maxHeartbeats 3900000 in
theorem bounded {K : Type*} [Field K] [CharP K 2]
    (x₀ : K) (m₀ r : ℕ) (hm₀ : 0 < m₀) (hx : x₀^m₀ = 1) (hr : 2 ≤ r)
    (P : ℤ[X]) (hP : aeval x₀ P=0)
    (hQ : P^2 ∣ ∑ n ∈ range r, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2*m₀ ∧ (k=r ∨ k=2*m₀) ∧ ∃ D : ℤ[X] → ℤ[X],
    (∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a) ∧
    let x := x₀
    let f : ℤ[X] := ∑ n ∈ range k, ∏ j ∈ Icc 1 n, X*(1+X^j)^2
    let g := derivative f
    let E (a : ℤ[X]) := aeval x (D a)
    let U (a : ℤ[X]) := E (D a)
    let L (a : ℤ[X]) := (taylor x (a.map (Int.castRingHom K))).coeff 2
    aeval x f = 0 ∧ aeval x g = 0 ∧ E f = 0 ∧ E g = 0 ∧
      (U g * L f ^ 4 - U f * L g ^ 4)^2 = U f * L f ^ 12 := by
  let T (n : ℕ) : ℤ[X] := ∏ j ∈ Icc 1 n, X * (1+X^j)^2
  let Q (k : ℕ) : ℤ[X] := ∑ n ∈ range k, T n
  let D (f : ℤ[X]) : ℤ[X] := Classical.choose (defect f)
  have spec (f : ℤ[X]) : f.comp (X^2) = f^2-2*D f :=
    Classical.choose_spec (defect f)

  have d_add (f g : ℤ[X]) : D (f+g) = D f + D g + f*g := by
    have h := spec (f+g)
    rw [add_comp,spec f,spec g] at h
    apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
    linear_combination h

  have d_mul (f g : ℤ[X]) : D (f*g) = f^2*D g + D f*g^2 - 2*D f*D g := by
    have h := spec (f*g)
    rw [mul_comp,spec f,spec g] at h
    apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
    linear_combination h

  have d_sq (f : ℤ[X]) : D (f^2) = 2*(D f*(f^2-D f)) := by
    rw [sq,d_mul]
    ring

  have d_twice (f : ℤ[X]) : D (2*f) = 2*D f + f^2 := by
    rw [two_mul,d_add]; ring

  let E (x : K) (f : ℤ[X]) : K := aeval x (D f)
  let U (x : K) (f : ℤ[X]) : K := E x (D f)

  have e_add (x : K) (f g : ℤ[X]) :
      E x (f+g) = E x f + E x g + aeval x f * aeval x g := by
    simp only [E,d_add,_root_.map_add,_root_.map_mul]

  have e_mul (x : K) (f g : ℤ[X]) :
      E x (f*g) = (aeval x f)^2*E x g + E x f*(aeval x g)^2 := by
    simp only [E,d_mul,_root_.map_add,_root_.map_sub,_root_.map_pow,_root_.map_mul,
      _root_.map_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,sub_zero]

  have e_twice (x : K) (f : ℤ[X]) : E x (2*f) = (aeval x f)^2 := by
    simp only [E,d_twice,_root_.map_add,_root_.map_mul,_root_.map_pow,
      _root_.map_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,zero_add]

  have e_sq (x : K) (f : ℤ[X]) : E x (f^2) = 0 := by
    simp only [E,d_sq,_root_.map_mul,_root_.map_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul]

  have u_add {x : K} {f g : ℤ[X]} (hf : aeval x f = 0) (hg : aeval x g = 0)
      (hd : E x f = 0) : U x (f+g) = U x f + U x g := by
    change aeval x (D f) = 0 at hd
    simp only [U,d_add,e_add,e_mul,_root_.map_add,_root_.map_mul,hf,hg,hd,
      zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,zero_add]

  have u_twice {x : K} {f : ℤ[X]} (hf : aeval x f = 0) :
      U x (2*f) = (E x f)^2 := by
    simp only [U,d_twice,e_add,e_twice,e_sq,_root_.map_mul,_root_.map_pow,hf,
      zero_pow (by decide : 2≠0),mul_zero,add_zero]
    rfl

  have e_square_factor {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (G : ℤ[X]) :
      E x (P^2*G) = 0 := by
    simp [e_mul,e_sq,hp]

  have u_square_factor {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (G : ℤ[X]) :
      U x (P^2*G) = (E x P)^4 * (aeval x G)^4 := by
    have hu : E x (D (P^2)) = (E x P)^4 := by
      rw [d_sq, e_twice, _root_.map_mul, _root_.map_sub, _root_.map_pow,hp]
      unfold E
      ring
    have hd : aeval x (D (P^2)) = 0 := e_sq x P
    have ht : D (P^2*G) = ((P^2)^2*D G + D (P^2)*G^2) + 2*(-(D (P^2)*D G)) := by
      rw [d_mul]; ring
    simp only [U,ht,e_add,e_mul,e_sq,_root_.map_ofNat,CharTwo.two_eq_zero (R:=K),hu, _root_.map_mul,_root_.map_add,
      _root_.map_pow,_root_.map_neg,hd,hp,zero_pow (by decide : 2≠0),mul_zero,
      zero_mul,add_zero,zero_add,neg_zero]
    ring

  have u_deriv {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (G : ℤ[X]) :
      U x (derivative (P^2 * G)) = (E x P)^4 * (aeval x (derivative G))^4 +
        (E x P)^2 * (aeval x (derivative P) * aeval x G)^4 := by
    have der : derivative (P^2*G) = P^2*derivative G + 2*(P*(derivative P*G)) := by
      rw [derivative_mul,derivative_pow]
      norm_num
      ring
    rw [der,u_add (by simp [hp]) (by simp [hp]) (e_square_factor hp _),
      u_square_factor hp,u_twice (by simp [hp]),e_mul,hp,_root_.map_mul]
    ring

  let expand (x : K) : ℤ[X] →+* K[X] :=
    (taylorAlgHom x).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom K))

  have constant (x : K) (f : ℤ[X]) : (expand x f).coeff 0 = aeval x f := by
    change (taylor x (f.map (Int.castRingHom K))).coeff 0 = _
    rw [taylor_coeff_zero,eval_map,aeval_def]
    rfl

  let L (x : K) (f : ℤ[X]) := (expand x f).coeff 2

  have l_sq {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (G : ℤ[X]) :
      L x (P^2*G) = ((expand x P).coeff 1)^2 * aeval x G := by
    unfold L
    rw [_root_.map_mul,_root_.map_pow,sq]
    simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,constant,hp]
    left
    ring

  have l_deriv {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (G : ℤ[X]) :
      L x (derivative (P^2*G)) =
        ((expand x P).coeff 1)^2 * aeval x (derivative G) := by
    rw [← l_sq hp]
    unfold L
    rw [derivative_mul,derivative_pow, Nat.cast_ofNat, _root_.map_ofNat]
    simp only [_root_.map_add,_root_.map_mul,_root_.map_ofNat,
      CharTwo.two_eq_zero (R:=K[X]),zero_mul,zero_add]

  have linear (x : K) (f : ℤ[X]) :
      (expand x f).coeff 1 = aeval x (derivative f) := by
    change (taylor x (f.map (Int.castRingHom K))).coeff 1 = _
    rw [taylor_coeff_one,derivative_map,eval_map,aeval_def]
    rfl

  have obstruction {x : K} {P : ℤ[X]} {k : ℕ} (hp : aeval x P = 0)
      (hq : P^2 ∣ Q k) :
      let f := Q k
      (U x (derivative f) * L x f ^ 4 - U x f * L x (derivative f) ^ 4)^2 =
        U x f * L x f ^ 12 := by
    intro f
    obtain ⟨G,hG⟩ := hq
    unfold f
    rw [hG,u_deriv hp,u_square_factor hp,l_sq hp,l_deriv hp,linear]
    ring
  let candidate (x : K) (k : ℕ) : Prop :=
    let f := Q k
    aeval x f = 0 ∧ aeval x (derivative f) = 0 ∧
    E x f = 0 ∧ E x (derivative f) = 0 ∧
    (U x (derivative f) * L x f ^ 4 - U x f * L x (derivative f) ^ 4)^2 =
      U x f * L x f ^ 12

  have necessary {x : K} {P : ℤ[X]} {k : ℕ}
      (hp : aeval x P = 0) (h : P^2 ∣ Q k) : candidate x k := by
    refine ⟨?_, ?_, ?_, ?_, obstruction hp h⟩
    · obtain ⟨G,hG⟩ := h
      simp [hG,hp]
    · obtain ⟨G,hG⟩ := h
      simp [hG, derivative_mul,derivative_pow,hp]
    · obtain ⟨G,hG⟩ := h
      exact hG.symm ▸ e_square_factor hp G
    · obtain ⟨G,hG⟩ := h
      have der : derivative (P^2*G) = P^2*derivative G + 2*(P*(derivative P*G)) := by
        rw [derivative_mul,derivative_pow]
        norm_num
        ring
      rw [hG,der,e_add,e_square_factor hp,e_twice]
      simp [hp]

  have tail_factor {m k : ℕ} (hm : 0 < m) (hk : 2*m ≤ k) :
      ((1+X^m)*(1+X^(2*m)))^2 ∣ Q k - Q (2*m) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold Q
    rw [sum_range_add,add_sub_cancel_left]
    apply dvd_sum
    intro j _
    let s := Icc 1 (2*m+j)
    let f := fun i => (X:ℤ[X]) * (1+X^i)^2
    have hs : m ∈ s := mem_Icc.mpr ⟨hm,by omega⟩
    have ht : 2*m ∈ s.erase m := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    change _ ∣ ∏ i ∈ s, f i
    rw [← mul_prod_erase _ f hs, ← mul_prod_erase _ f ht, mul_pow]
    exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

  have invis {x : K} {P : ℤ[X]} (hp : aeval x P = 0) (he : E x P = 0)
      (hd : aeval x (derivative P) = 0) (G : ℤ[X]) :
      let g := P^2*G
      ∀ W ∈ ({g, derivative g} : Set ℤ[X]),
        aeval x W = 0 ∧ E x W = 0 ∧ U x W = 0 ∧ L x W = 0 := by
    intro g W hW
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with (rfl | rfl)
    · exact ⟨by simp [g,hp],e_square_factor hp _,by simp [g,u_square_factor hp,he],
        by simp [g,l_sq hp,linear,hd]⟩
    · refine ⟨by simp [g,derivative_mul,derivative_pow,hp], ?_,
        by unfold g; rw [u_deriv hp,he]; ring,
        by unfold g; rw [l_deriv hp,linear,hd]; ring⟩
      have der : derivative (P^2*G) = P^2*derivative G + 2*(P*(derivative P*G)) := by
        rw [derivative_mul,derivative_pow]
        norm_num
        ring
      unfold g
      rw [der,e_add,e_square_factor hp,e_twice]
      simp [hp]

  have descend {k m : ℕ} {x : K} (hm : 0 < m) (hx : x^m = 1)
      (hk : 2*m ≤ k) (hc : candidate x k) : candidate x (2*m) := by
    let P : ℤ[X] := (1+X^m)*(1+X^(2*m))
    have h1 : aeval x (1+X^m : ℤ[X]) = 0 := by
      simp [hx,one_add_one_eq_two,CharTwo.two_eq_zero (R:=K)]
    have h2 : aeval x (1+X^(2*m) : ℤ[X]) = 0 := by
      rw [mul_comm 2 m,pow_mul]
      simp [hx,one_add_one_eq_two,CharTwo.two_eq_zero (R:=K)]
    have hp : aeval x P = 0 := by unfold P; rw [_root_.map_mul,h1,zero_mul]
    have he : E x P = 0 := by unfold P; rw [e_mul,h1,h2]; ring
    have hd : aeval x (derivative P) = 0 := by
      unfold P
      rw [derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul,h1,h2]; ring
    obtain ⟨G,hG⟩ := tail_factor hm hk
    let g := P^2 * (-G)
    have hg : Q (2*m) = Q k + g := by
      unfold g P
      linear_combination -hG
    have ht := invis hp he hd (-G)
    obtain ⟨a,b,c,d⟩ := ht g (by simp [g])
    obtain ⟨a',b',c',d'⟩ := ht (derivative g) (by simp [g])
    have addL (u v : ℤ[X]) : L x (u+v) = L x u + L x v := by
      simp only [L,_root_.map_add,coeff_add]
    obtain ⟨t1,t2,t3,t4,t5⟩ := hc
    unfold candidate
    dsimp only
    rw [hg,_root_.map_add,derivative_add,_root_.map_add,e_add,e_add,
      u_add t2 a' t4,u_add t1 a t3,addL,addL]
    simp only [a,b,c,d,a',b',c',d',t1,t2,t3,t4,zero_mul,add_zero,t5,and_self]

  have hc := necessary (k:=r) hP hQ
  by_cases hk : r ≤ 2*m₀
  · exact ⟨r,hr,hk,Or.inl rfl,D,spec,hc⟩
  · exact ⟨2*m₀,by omega,le_rfl,Or.inr rfl,D,spec,descend hm₀ hx (by omega) hc⟩

-- Two integral factor lemmas adapted from @masmt555's first reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/mo-262380.R1.lean#L613-L636 (via LTS Wiki)
theorem truncation_monic_degree {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 0<k) :
    (∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2).IsMonicOfDegree (k^2-1) := by
  let a (n : ℕ) := ∏ j ∈ Icc 1 n, (X:R[X])*(1+X^j)^2
  have ha (i : ℕ) : (a i).IsMonicOfDegree (i*(i+2)) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have powmon : ((1:R[X])+X^(i+1)).IsMonicOfDegree (i+1) :=
        (isMonicOfDegree_X_pow R (i+1)).add_left (by simp)
      have product := ih.mul ((isMonicOfDegree_X R).mul (powmon.pow 2))
      change (∏ j ∈ Icc 1 (i+1), (X:R[X])*(1+X^j)^2).IsMonicOfDegree _
      rw [Finset.prod_Icc_succ_top (by omega)]
      convert product using 1; ring
  have sum_degree (i : ℕ) : (∑ j ∈ range (i+1), a j).IsMonicOfDegree (i*(i+2)) := by
    induction i with
    | zero => simpa using ha 0
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (ha (i+1)).add_left (by rw [ih.natDegree_eq]; nlinarith)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  convert sum_degree i using 1
  change (i+1)^2-1=i*(i+2)
  rw [show (i+1)^2=i*(i+2)+1 by ring]
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/mo-262380.R1.lean#L678-L703 (via LTS Wiki)
theorem integral_square_of_complex {Q : ℤ[X]} (hQ : Q.Monic)
    (h : ¬(Q.map (algebraMap ℤ ℂ)).roots.Nodup) :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P^2 ∣ Q := by
  let q := Q.map (algebraMap ℤ ℚ)
  have hq : q.Monic := hQ.map _
  have hn : ¬ Squarefree q := by
    intro hs
    have sep := (PerfectField.separable_iff_squarefree.mpr hs)
    have hnodup := (Polynomial.nodup_roots (sep.map (f:=algebraMap ℚ ℂ)))
    apply h
    simpa only [q,Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ ℂ] using hnodup
  rw [squarefree_iff_no_irreducibles hq.ne_zero] at hn
  push Not at hn
  obtain ⟨p,hirr,h2⟩ := hn
  let u := normalize p
  have hu : u.Monic := monic_normalize hirr.ne_zero
  have hur : Irreducible u := (associated_normalize p).irreducible hirr
  have hu2 : u^2 ∣ q := (pow_dvd_pow_of_dvd (normalize_associated p).dvd 2).trans (by simpa [sq] using h2)
  have hud : u ∣ q := (dvd_pow_self _ (by decide : 2≠0)).trans hu2
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hQ hud
  rw [hu.leadingCoeff,C_1,mul_one] at hP
  have hPM : P.Monic := (IsFractionRing.injective ℤ ℚ).monic_map_iff.mpr (hP ▸ hu)
  have hPI : Irreducible P :=
    (hPM.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mpr (hP ▸ hur)
  refine ⟨P,hPM,hPI,hQ.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ) (hPM.pow 2) ?_⟩
  rwa [Polynomial.map_pow,hP]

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

theorem least_period {K : Type*} [Field K] [CharP K 2] {x₀ : K} {u : ℕ} (hu : 0<u) (hx₀ : x₀^u=1) :
    ∃ m : ℕ, 0 < m ∧ IsPrimitiveRoot x₀ m ∧ Odd m := by
  let least (x : K) (m : ℕ) : Prop :=
    0 < m ∧ x^m=1 ∧ ∀ j, 0 < j → j < m → x^j ≠ 1

  have first {x : K} {n : ℕ} (hn : 0 < n) (hx : x^n=1) :
      ∃ m, least x m ∧ Odd m := by
    classical
    have ex : ∃ j : ℕ, 0 < j ∧ x^j=1 := ⟨n,hn,hx⟩
    let m := Nat.find ex
    have hm : 0 < m ∧ x^m=1 := Nat.find_spec ex
    have he : least x m := by
      refine ⟨hm.1,hm.2,?_⟩
      intro i hi him hh
      exact him.not_ge (Nat.find_min' ex ⟨hi,hh⟩)
    refine ⟨m,he,?_⟩
    rcases Nat.even_or_odd m with h | h
    · obtain ⟨r,hr⟩ := h
      have hp := hm.1
      have hs : (x^r+1)^2=0 := by
        rw [add_sq,CharTwo.two_eq_zero (R:=K),zero_mul,zero_mul,add_zero,one_pow,
          sq,←pow_add,←hr,hm.2,one_add_one_eq_two,CharTwo.two_eq_zero]
      have hw : x^r+1=0 := sq_eq_zero_iff.mp hs
      have hh : x^r=1 := by linear_combination hw - CharTwo.two_eq_zero (R:=K)
      exact False.elim (he.2.2 r (by omega) (by omega) hh)
    · exact h

  have prim {x : K} {m : ℕ} (hp : least x m) : IsPrimitiveRoot x m := by
    refine ⟨hp.2.1,?_⟩
    intro i hi
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    apply hp.2.2 (i%m) (Nat.pos_of_ne_zero h) (Nat.mod_lt _ hp.1)
    conv_rhs => rw [←hi,←Nat.mod_add_div i m,pow_add,pow_mul,hp.2.1,one_pow,mul_one]

  obtain ⟨m,hl,hm⟩ := first hu hx₀
  exact ⟨m,hl.1,prim hl,hm⟩

theorem witness {k : ℕ} (hk : 2 ≤ k) (bad :
    ¬(∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℂ[X])*(1+X^j)^2).roots.Nodup) :
    let K := AlgebraicClosure (ZMod 2)
    ∃ (x : K) (m : ℕ) (P : ℤ[X]), 0 < m ∧ Odd m ∧ IsPrimitiveRoot x m ∧
      aeval x P=0 ∧ P.Monic ∧ P^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2 := by
  intro K
  let T (n : ℕ) : ℤ[X] := ∏ j ∈ Icc 1 n, X * (1+X^j)^2
  let Q (k : ℕ) : ℤ[X] := ∑ n ∈ range k, T n
  have hQ : (Q k).Monic :=
    (truncation_monic_degree (R:=ℤ) (k:=k) (by omega)).monic
  have hm : (Q k).map (algebraMap ℤ ℂ) =
      ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℂ[X])*(1+X^j)^2 := by
    simp [Q, T,Polynomial.map_sum,Polynomial.map_prod,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow]
  obtain ⟨P,hP,hi,hs⟩ := integral_square_of_complex hQ (hm ▸ bad)
  have hd : P.natDegree ≠ 0 := by
    intro ht
    have hc := eq_C_of_natDegree_eq_zero ht
    have he : P.coeff 0 = 1 := by simpa [leadingCoeff,ht] using hP.leadingCoeff
    rw [he,C_1] at hc
    exact hi.not_isUnit (hc ▸ isUnit_one)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ (AlgebraicClosure (ZMod 2)))) (by
    rw [hP.degree_map,Polynomial.degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hd)
  have hxP : aeval x P=0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    exact hx
  have h0 : x≠0 := by
    intro he
    have hz : aeval x (Q k)=0 := by
      obtain ⟨G,hG⟩ := hs
      rw [hG,_root_.map_mul,_root_.map_pow,hxP]
      ring
    subst x
    have tt (i : ℕ) : aeval (0 : AlgebraicClosure (ZMod 2)) (T (i+1)) = 0 := by
      unfold T
      rw [prod_Icc_succ_top (by omega)]
      simp
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    unfold Q at hz
    rw [sum_range_succ', _root_.map_add,_root_.map_sum] at hz
    have ht : ∑ j ∈ range i, aeval (0 : AlgebraicClosure (ZMod 2)) (T (j+1)) = 0 :=
      sum_eq_zero fun j _ => tt j
    have he := congrArg (fun a : AlgebraicClosure (ZMod 2) => a + aeval (0 : AlgebraicClosure (ZMod 2)) (T 0)) ht
    replace hz := he.symm.trans hz
    rw [zero_add,show T 0 = 1 by simp [T],_root_.map_one] at hz
    exact one_ne_zero hz
  obtain ⟨n,hn,hxn⟩ := period h0
  obtain ⟨m,hm,hp,ho⟩ := least_period hn hxn
  exact ⟨x,m,P,hm,ho,hp,hxP,hP,hs⟩

theorem return_time {K : Type*} [Field K] [CharP K 2] {x : K} {P : ℤ[X]} {k : ℕ}
    (hk : 2 ≤ k) (hx : aeval x P=0) (hp : P.Monic)
    (hd : P^2 ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) :
    ∃ d : ℕ, 0 < d ∧ 2*d < k^2 ∧ x^(2^d)=x := by
  have hq := truncation_monic_degree (R:=ℤ) (k:=k) (by omega)
  have hdeg := natDegree_le_of_dvd hd hq.monic.ne_zero
  rw [natDegree_pow,hq.natDegree_eq] at hdeg
  let f := P.map (algebraMap ℤ K)
  have hf : f≠0 := (hp.map _).ne_zero
  let y : ℕ → K := fun n => x^(2^n)
  have hr (i : ℕ) : eval (y i) f=0 := by
    have he : (iterateFrobenius K 2 i).comp (aeval x : ℤ[X] →ₐ[ℤ] K).toRingHom =
        (aeval (y i) : ℤ[X] →ₐ[ℤ] K).toRingHom := by
      ext
      · simp [y]
      · change iterateFrobenius K 2 i (aeval x (X:ℤ[X])) = aeval (y i) (X:ℤ[X])
        rw [aeval_X,aeval_X,iterateFrobenius_def]
    have hv := DFunLike.congr_fun he P
    change iterateFrobenius K 2 i (aeval x P) = aeval (y i) P at hv
    rw [hx,_root_.map_zero,aeval_def,eval₂_eq_eval_map] at hv
    exact hv.symm
  by_contra! h
  have hsq : 0 < k^2 := by positivity
  have sep {i j : ℕ} (hi : i < j) (hj : j ≤ P.natDegree) (he : y i = y j) : False := by
    apply h (j-i) (by omega) (by omega)
    apply (iterateFrobenius K 2 i).injective
    simp only [iterateFrobenius_def,←pow_mul,←pow_add,Nat.sub_add_cancel hi.le]
    exact he.symm
  have hin : Function.Injective (fun a : Fin (P.natDegree+1) => y a.val) := by
    intro a b he
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with ht|ht|ht
    · exact False.elim (sep ht (Nat.le_of_lt_succ b.isLt) he)
    · exact ht
    · exact False.elim (sep ht (Nat.le_of_lt_succ a.isLt) he.symm)
  apply hf
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hin (fun i => hr i.val)
  unfold f
  rw [Fintype.card_fin,hp.natDegree_map]
  exact Nat.lt_succ_self _

def H1 : Prop :=
  let K := AlgebraicClosure (ZMod 2)
  let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
  ∀ (x : K) (m k : ℕ), Odd m → IsPrimitiveRoot x m → 2 ≤ k →
    k+1 < m → Q x k=0 →
    (∃ d : ℕ, 0 < d ∧ 2*d < k^2 ∧ x^(2^d)=x) →
    ∀ D : ℤ[X] → ℤ[X], (∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a) →
    ¬(
    let f : ℤ[X] := ∑ n ∈ range k, ∏ j ∈ Icc 1 n, X*(1+X^j)^2
    let g := derivative f
    let E (a : ℤ[X]) := aeval x (D a)
    let U (a : ℤ[X]) := E (D a)
    let L (a : ℤ[X]) := (taylor x (a.map (Int.castRingHom K))).coeff 2
    aeval x f = 0 ∧ aeval x g = 0 ∧ E f = 0 ∧ E g = 0 ∧
      (U g * L f ^ 4 - U f * L g ^ 4)^2 = U f * L f ^ 12)

def H2 : Prop :=
  let K := AlgebraicClosure (ZMod 2)
  let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
  ∀ (x : K) (m k : ℕ), Odd m → IsPrimitiveRoot x m → 2 ≤ k →
    k+1=m → Q x k=0 → x * Q x m=1 →
    (∃ d : ℕ, 0 < d ∧ 2*d < k^2 ∧ x^(2^d)=x) →
    (∀ s : ℕ, m ≠ 3^(s+1)) →
    (m.Prime → m≠3 → ¬(∀ a : ℕ, 0 < a → a < m → ∃ d : ℕ, 2^d % m = a)) →
    (∀ p s : ℕ, p.Prime → Odd p → p≠3 → m=p^(s+1) →
      p^2 ∣ 2^(p-1)-1 ∨ (Odd (s+1) ∧ ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a))) →
    (∀ p n : ℕ, p.Prime → Odd p → p≠3 → Odd n → m=n*p →
      (∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, x^(2^d)=x*(x^n)^a) →
      Q (x^(p^2)) n=0) →
    ∀ D : ℤ[X] → ℤ[X], (∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a) →
    ¬(
    let f : ℤ[X] := ∑ n ∈ range k, ∏ j ∈ Icc 1 n, X*(1+X^j)^2
    let g := derivative f
    let E (a : ℤ[X]) := aeval x (D a)
    let U (a : ℤ[X]) := E (D a)
    let L (a : ℤ[X]) := (taylor x (a.map (Int.castRingHom K))).coeff 2
    aeval x f = 0 ∧ aeval x g = 0 ∧ E f = 0 ∧ E g = 0 ∧
      (U g * L f ^ 4 - U f * L g ^ 4)^2 = U f * L f ^ 12)

def H3 : Prop :=
  let K := AlgebraicClosure (ZMod 2)
  let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
  ∀ (x : K) (m k : ℕ), Odd m → IsPrimitiveRoot x m → 2 ≤ k →
    m ≤ k → k ≤ 2*m → Q x m=0 →
    (¬3 ∣ m → ∀ d : ℕ, Odd d → x^(4^d)≠x) →
    (∀ s : ℕ, m ≠ 3^(s+1)) →
    (m.Prime → m≠3 → ¬(∀ a : ℕ, 0 < a → a < m → ∃ d : ℕ, 2^d % m = a)) →
    (∀ p s : ℕ, p.Prime → Odd p → p≠3 → m=p^(s+1) →
      p^2 ∣ 2^(p-1)-1 ∨ (Odd (s+1) ∧ ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a))) →
    (∀ p n : ℕ, p.Prime → Odd p → p≠3 → Odd n → m=n*p →
      (∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, x^(2^d)=x*(x^n)^a) →
      Q (x^(p^2)) n=0) →
    ∀ D : ℤ[X] → ℤ[X], (∀ a : ℤ[X], a.comp (X^2)=a^2-2*D a) →
    ¬(
    let f : ℤ[X] := ∑ n ∈ range k, ∏ j ∈ Icc 1 n, X*(1+X^j)^2
    let g := derivative f
    let E (a : ℤ[X]) := aeval x (D a)
    let U (a : ℤ[X]) := E (D a)
    let L (a : ℤ[X]) := (taylor x (a.map (Int.castRingHom K))).coeff 2
    aeval x f = 0 ∧ aeval x g = 0 ∧ E f = 0 ∧ E g = 0 ∧
      (U g * L f ^ 4 - U f * L g ^ 4)^2 = U f * L f ^ 12)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_262380.main := by
  intro hshort hnear hperiod r hr
  dsimp only
  by_contra bad
  obtain ⟨x,m,P,hm,ho,hx,hp,hmon,hd⟩ := witness hr bad
  obtain ⟨k,hk,hmax,hchoice,D,hspec,hc⟩ := bounded x m r hm hx.pow_eq_one hr P hp hd
  let K := AlgebraicClosure (ZMod 2)
  let Q (z : K) (j : ℕ) := ∑ i ∈ range j, ∏ b ∈ Icc 1 i, z*(1+z^b)^2
  have hv : Q x k=0 := by
    have he := hc.1
    simpa only [Q,_root_.map_sum,_root_.map_prod,_root_.map_mul,_root_.map_add,
        _root_.map_one,_root_.map_pow,aeval_X] using he
  have hret (h : k < m) : ∃ d : ℕ, 0 < d ∧ 2*d < k^2 ∧ x^(2^d)=x := by
    have he : k=r := by omega
    rw [he]
    exact return_time hr hp hmon hd
  by_cases h : k+1 < m
  · exact hshort x m k ho hx hk h hv (hret (by omega)) D hspec hc
  have hb : Q x m=0 ∨ ∃ j : ℕ, j+1=m ∧ Q x j=0 := by
    by_cases ht : m ≤ k
    · exact Or.inl ((truncate hm hx.pow_eq_one ht).symm.trans hv)
    · exact Or.inr ⟨k,by omega,hv⟩
  have ht := exclude_three ho hx hb
  have hprime : m.Prime → m≠3 → ¬(∀ a : ℕ, 0 < a → a < m → ∃ d : ℕ, 2^d % m = a) := by
    intro hpr h3
    let _ : Fact m.Prime := ⟨hpr⟩
    exact prime_case h3 ho hx hb
  have hpow : ∀ p s : ℕ, p.Prime → Odd p → p≠3 → m=p^(s+1) →
      p^2 ∣ 2^(p-1)-1 ∨ (Odd (s+1) ∧ ¬(∀ a : ℕ, 0 < a → a < p → ∃ d : ℕ, 2^d % p = a)) := by
    intro p s hpr hp h3 he
    subst m
    let _ : Fact p.Prime := ⟨hpr⟩
    exact tower h3 hp hx hb
  have hdesc : ∀ p n : ℕ, p.Prime → Odd p → p≠3 → Odd n → m=n*p →
      (∃ b < p, ∀ a < p, a ≠ b → ∃ d : ℕ, x^(2^d)=x*(x^n)^a) → Q (x^(p^2)) n=0 := by
    intro p n hpr hp h3 hn he horb
    subst m
    let _ : Fact p.Prime := ⟨hpr⟩
    exact lift_descent h3 hp hn hx horb hb
  by_cases hm' : m ≤ k
  · have hzero := (truncate hm hx.pow_eq_one hm').symm.trans hv
    have hg : ¬3 ∣ m → ∀ d : ℕ, Odd d → x^(4^d)≠x := by
      intro h3
      exact gauss_obstruction ho h3 hx.pow_eq_one hzero
    exact hperiod x m k ho hx hk hm' hmax hzero hg ht hprime hpow hdesc D hspec hc
  · have he : k+1=m := by omega
    exact hnear x m k ho hx hk he hv (one_short ho hx he hv) (hret (by omega))
      ht hprime hpow hdesc D hspec hc

end OMA.R_mo_262380_R2
