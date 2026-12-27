import OMAReductions.R_mo_491563_R1
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
The residue of a central trinomial coefficient modulo a prime is the product
of the one-digit residues in that base (Deutsch–Sagan). For a putative e-th
power, each nonzero product has multiplicative order dividing
(p−1)/gcd(e,p−1). The three hypotheses require these finite digit tests.

Sun's central-trinomial perfect-power conjecture (MO 491563). For every n≥1,
(-4)^n T_n ≡ -2(n+1) Catalan(n-1) modulo 27. We obtain the congruence
from (X-1)^2+3X, nilpotence of 3X, and the central-binomial recurrence.
Krattenthaler and Müller, arXiv:1308.2856, §10, give a related modulo-27
generating function. The binary digit test comes from the expansion of F(X)^2 around F(X²) modulo 4. The modulo-three digit criterion is due to Deutsch
and Sagan. The result includes the earlier desk subfamily of @zhoubobby.
Credit: @KishanBagaria.
Uses: #680693.
-/

namespace OMA.R_mo_491563_R1_H1_R3
open Finset Polynomial
open OMA.S_mo_491563

theorem central_as_coeff (R : Type) [CommRing R] (n : ℕ) :
    ((X^2 + X + 1 : R[X])^n).coeff n = (centralTrinomial n : R) := by
  classical
  rw [show (X^2 + X + 1 : R[X]) = (X^2+1)+X by ring, add_pow,
    ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, ← C_eq_natCast, coeff_mul_C]
  have term (j : ℕ) (hj : j ∈ range (n+1)) :
      (((X^2+1 : R[X])^j * X^(n-j)).coeff n) =
        if 2 ∣ j then (j.choose (j/2) : R) else 0 := by
    have h := mem_range.mp hj
    rw [coeff_mul_X_pow', if_pos (by omega), show n-(n-j)=j by omega]
    rw [show (X^2+1 : R[X])^j = expand R 2 ((X+1)^j) by simp,
      coeff_expand (by decide : 0 < 2), coeff_X_add_one_pow]
  unfold centralTrinomial
  push_cast
  calc
    _ = ∑ j ∈ range (n+1), if 2∣j then (j.choose (j/2):R)*(n.choose j:R) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [term j hj]
      split <;> simp
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun j _ => j/2) (fun i _ => 2*i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter,mem_range] at *
        omega
      · intro i hi
        simp only [mem_filter,mem_range] at *
        exact ⟨by omega, dvd_mul_right _ _⟩
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        omega
      · intro i _
        omega
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        rw [show 2*(j/2)=j by omega, mul_comm]

lemma nil_binomial {R : Type} [CommRing R] (a b : R) (nil : b^3=0) (n : ℕ) :
    (a+b)^(n+2) = a^(n+2) + (n+2:R)*a^(n+1)*b +
      ((n+2).choose 2:R)*a^n*b^2 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega, pow_succ (a+b), ih,
      Nat.choose_succ_succ (n+2) 1]
    push_cast
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
    simp only [pow_succ a]
    linear_combination ((↑((n+2).choose 2):R)*a^n) * nil

theorem central_truncated (n : ℕ) :
    ((-1 : ZMod 27)^(n+2))*(centralTrinomial (n+2) : ZMod 27) =
      ((n+2).centralBinom : ZMod 27) - 3*(n+2)*(n+1).centralBinom +
        9*((n+2).choose 2)*n.centralBinom := by
  have diag (m j : ℕ) : ((((X-1 : (ZMod 27)[X])^2)^m * X^j).coeff (m+j)) =
      (-1 : ZMod 27)^m * m.centralBinom := by
    rw [coeff_mul_X_pow, ← pow_mul, show (X-1 : (ZMod 27)[X])=X+C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow, show 2*m-m=m by omega, Nat.centralBinom]
  rw [← central_as_coeff, show (X^2+X+1 : (ZMod 27)[X])=(X-1)^2+(3: (ZMod 27)[X])*X by ring,
    nil_binomial _ _ (by rw [mul_pow]; norm_num; change C (27 : ZMod 27) * _ = 0; rw [show (27:ZMod 27)=0 by decide, map_zero, zero_mul])]
  simp only [coeff_add]
  have p0 := diag (n+2) 0
  have p1 := diag (n+1) 1
  have p2 := diag n 2
  simp only [pow_zero, mul_one, add_zero] at p0
  have h1 (a : (ZMod 27)[X]) :
      (((n:(ZMod 27)[X])+2) * a * (3 * X)) = C ((n+2 : ZMod 27)*3) * (a*X^1) := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, pow_one]; ring
  have h2 (a : (ZMod 27)[X]) :
      (((n+2).choose 2) : (ZMod 27)[X]) * a * (3*X)^2 =
        C (((n+2).choose 2 : ZMod 27)*9) * (a*X^2) := by
    simp only [map_mul, map_natCast, map_ofNat]; ring
  rw [h1, h2, coeff_C_mul, coeff_C_mul, p0, p1, p2]
  have sign : ((-1:ZMod 27)^n)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp only [pow_succ (-1:ZMod 27)]
  linear_combination (↑(n+2).centralBinom - 3*(↑n+2)*↑(n+1).centralBinom +
        9*↑((n+2).choose 2)*↑n.centralBinom)*sign

theorem assemble (k t x y z : ZMod 27)
    (ht : 2*t=k*(k-1)) (hx : k*x=(4*k-2)*y) (hy : (k-1)*y=(4*k-6)*z) :
    (1+3*k+9*t)*(x-3*k*y+9*t*z) = x-6*y := by
  have half : (14 : ZMod 27)*2=1 := by decide
  have ht' : t=14*k*(k-1) := by
    calc t = (14*2)*t := by rw [half, one_mul]
         _ = _ := by linear_combination 14*ht
  subst t
  linear_combination (norm := ring_nf) (3+9*14*(k-1))*hx + 9*(k-1)*hy
  simp [show (729:ZMod 27)=0 by decide, show (216:ZMod 27)=0 by decide, show (864:ZMod 27)=0 by decide, show (15660:ZMod 27)=0 by decide, show (378:ZMod 27)=0 by decide, show (31374:ZMod 27)=0 by decide, show (15876:ZMod 27)=0 by decide, show (243:ZMod 27)=0 by decide, show (54:ZMod 27)=0 by decide]

theorem central_binomial_congruence (n : ℕ) :
    ((-4:ZMod 27)^(n+1)) * (centralTrinomial (n+1):ZMod 27) =
    ((n+1).centralBinom : ZMod 27) - 6*n.centralBinom := by
  cases n with
  | zero => decide
  | succ n =>
    let k : ZMod 27 := ↑n+2
    let t : ZMod 27 := ((n+2).choose 2 : ℕ)
    have t_nat : (n+2)*(n+1)=(n+2).choose 2*2 := by
      simpa using Nat.add_one_mul_choose_eq (n+1) 1
    have ht : 2*t=k*(k-1) := by
      dsimp [k,t]
      have := congrArg (fun s:ℕ => (s:ZMod 27)) t_nat
      push_cast at this
      linear_combination -this
    have hx : k*(n+2).centralBinom=(4*k-2)*(n+1).centralBinom := by
      have := congrArg (fun s:ℕ => (s:ZMod 27)) (Nat.succ_mul_centralBinom_succ (n+1))
      push_cast at this
      dsimp [k]
      linear_combination this
    have hy : (k-1)*(n+1).centralBinom=(4*k-6)*n.centralBinom := by
      have := congrArg (fun s:ℕ => (s:ZMod 27)) (Nat.succ_mul_centralBinom_succ n)
      push_cast at this
      dsimp [k]
      linear_combination this
    have pw : (4:ZMod 27)^(n+2) = 1+3*k+9*t := by
      have e := nil_binomial (1:ZMod 27) 3 (by decide) n
      norm_num at e
      dsimp [k,t]
      linear_combination e
    change (-4:ZMod 27)^(n+2)*_ = _
    rw [show (-4:ZMod 27)=4*(-1) by decide, mul_pow, mul_assoc, central_truncated, pw]
    exact assemble k t _ _ _ ht hx hy

theorem central_catalan_congruence (n : ℕ) :
    (-(4:ℤ))^(n+1) * (centralTrinomial (n+1) : ℤ) ≡
    -2*(n+2)*((n.centralBinom / (n+1) : ℕ) : ℤ) [ZMOD 27] := by
  let q := n.centralBinom / (n+1)
  have qeq : (n+1)*q=n.centralBinom := Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have next : (n+1).centralBinom = 2*(2*n+1)*q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega)
    rw [Nat.succ_mul_centralBinom_succ, ←qeq]
    ring
  apply (ZMod.intCast_eq_intCast_iff _ _ 27).mp
  push_cast
  change (-4:ZMod 27)^(n+1)*(centralTrinomial (n+1):ZMod 27) = -2*(↑n+2)*(q:ZMod 27)
  rw [central_binomial_congruence, next, ←qeq]
  push_cast
  ring

theorem exact_test (n : ℕ) (P : ℕ) (hp : P ∣ 27) :
    P ∣ centralTrinomial (n+1) ↔ P ∣ (n+2)*(n.centralBinom/(n+1)) := by
  have eqn := (central_catalan_congruence n).of_dvd (show (P:ℤ)∣27 by exact_mod_cast hp)
  have a : IsCoprime (-(4:ℤ)) (P:ℤ) := by
    apply IsCoprime.of_isCoprime_of_dvd_right (y := (27:ℤ))
    · exact ⟨-7,-1,by decide⟩
    · exact_mod_cast hp
  have b : IsCoprime (-2:ℤ) (P:ℤ) := by
    apply IsCoprime.of_isCoprime_of_dvd_right (y := (27:ℤ))
    · exact ⟨13,1,by decide⟩
    · exact_mod_cast hp
  have h := eqn.dvd_iff
  rw [show (-2:ℤ)*(↑n+2)*↑(n.centralBinom/(n+1)) =
     (-2:ℤ)*↑((n+2)*(n.centralBinom/(n+1))) by push_cast; ring] at h
  have lx : ∀ x y : ℤ, IsCoprime x (P:ℤ) → (((P:ℤ)∣x*y) ↔ ((P:ℤ)∣y)) := by
    intro x y cop
    exact ⟨fun h => cop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
  rw [lx _ _ (a.pow_left), lx _ _ b] at h
  exact_mod_cast h

lemma nine_unit (j : ℕ) : (-4:ZMod 27)^j *9 = if j%2=0 then 9 else 18 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, mul_right_comm, ih]
    split_ifs with h h' h'
    · omega
    · decide
    · decide
    · omega

theorem square_residue (n b : ℕ) (hp : 3 ∣ b)
    (hn : ¬27 ∣ (n+2)*(n.centralBinom/(n+1)))
    (eqn : centralTrinomial (n+1)=b^2) :
    ((n+2)*(n.centralBinom/(n+1)))%27 = if (n+1)%2=0 then 9 else 18 := by
  let D := (n+2)*(n.centralBinom/(n+1))
  have z : ¬(b:ZMod 27)^2=0 := by
    intro h
    apply hn
    apply (exact_test n 27 (dvd_refl _)).mp
    rw [eqn, ← ZMod.natCast_eq_zero_iff, Nat.cast_pow]
    exact h
  obtain ⟨a, rfl⟩ := hp
  have classification : ∀ t : ZMod 27, (3*t)^2=0 ∨ (3*t)^2=9 := by decide
  have nine : (3*(a:ZMod 27))^2=9 := (classification a).resolve_left (by simpa using z)
  have congrI : (-(4:ℤ))^(n+1)*(centralTrinomial (n+1):ℤ) ≡ -2*(D:ℤ) [ZMOD 27] := by
    simpa only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using central_catalan_congruence n
  have congr := (ZMod.intCast_eq_intCast_iff _ _ 27).mpr congrI
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] at congr
  rw [eqn] at congr
  push_cast at congr
  rw [nine, nine_unit] at congr
  have hD : (D:ZMod 27) = if (n+1)%2=0 then 9 else 18 := by
    have forced : ∀ x : ZMod 27, (9 = -2*x → x=9) ∧ (18 = -2*x → x=18) := by decide
    by_cases h : (n+1)%2=0
    · rw [if_pos h] at congr ⊢
      apply (forced _).1
      exact congr
    · rw [if_neg h] at congr ⊢
      apply (forced _).2
      exact congr
  change D%27=_
  by_cases h : (n+1)%2=0
  · rw [if_pos h] at hD ⊢
    exact (ZMod.natCast_eq_natCast_iff' D 9 27).mp hD
  · rw [if_neg h] at hD ⊢
    exact (ZMod.natCast_eq_natCast_iff' D 18 27).mp hD


private theorem two_term {R : Type} [CommRing R] (a b : R) (bb : b^2=0) (m : ℕ) :
    (a+b)^(m+1)=a^(m+1)+(m+1:R)*a^m*b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (a+b), ih]
    push_cast
    simp only [pow_succ a]
    linear_combination (↑m+1)*a^m*bb

private theorem dbl : ((X^2 + X + 1) : (ZMod 4)[X])^2 = expand (ZMod 4) 2 ((X^2 + X + 1) : (ZMod 4)[X]) + 2*(X*((X^2 + X + 1) : (ZMod 4)[X])) := by
  simp only [map_add,map_pow,expand_X,map_one]
  ring

private theorem even_center (Q : (ZMod 4)[X]) (k : ℕ) :
    (expand (ZMod 4) 2 Q * ((X^2 + X + 1) : (ZMod 4)[X])).coeff (2*k+1) = Q.coeff k := by
  simp only [ mul_add, mul_one, coeff_add]
  rw [coeff_mul_X_pow', coeff_mul_X, coeff_expand_mul' (by decide : 0<2)]
  rw [coeff_expand (by decide : 0<2) Q (2*k+1), if_neg (show ¬ 2∣(2*k+1) by omega)]
  split_ifs with hk
  · rw [coeff_expand (by decide : 0<2), if_neg (by omega)]; simp
  · simp

private theorem scaled_two (m : ℕ) :
    (2:ZMod 4)*((centralTrinomial m):ZMod 4)=2 := by
  unfold centralTrinomial
  push_cast
  rw [mul_sum]
  rw [sum_eq_single 0]
  · simp
  · intro j hj h
    obtain ⟨c,hc⟩ := Nat.two_dvd_centralBinom_of_one_le (show 0<j by omega)
    change 2*((m.choose (2*j) : ZMod 4)*(j.centralBinom:ZMod 4))=0
    rw [hc]; push_cast
    calc 2*((m.choose (2*j) : ZMod 4)*(2*c)) =
      4*((m.choose (2*j) : ZMod 4)*c) := by ring
      _ = 0 := by rw [show (4:ZMod 4)=0 by decide,zero_mul]
  · simp

private theorem binary_step (m : ℕ) :
    (centralTrinomial (2*(m+1)):ZMod 4)=(centralTrinomial (m+1):ZMod 4)+2*(m+1) ∧
    (centralTrinomial (2*(m+1)+1):ZMod 4)=(centralTrinomial (m+1):ZMod 4)+2*(m+1) := by
  have zero : (2*(X*((X^2 + X + 1) : (ZMod 4)[X])))^2=0 := by
    rw [mul_pow, show (2:(ZMod 4)[X])^2=4 by ring]
    change C (4:ZMod 4) * _ = 0
    rw [show (4:ZMod 4)=0 by decide, map_zero,zero_mul]
  have pair : ((X^2 + X + 1) : (ZMod 4)[X])^(2*(m+1))=expand (ZMod 4) 2 (((X^2 + X + 1) : (ZMod 4)[X])^(m+1)) +
       C (2*(m+1):ZMod 4) * (expand (ZMod 4) 2 (((X^2 + X + 1) : (ZMod 4)[X])^m)*((X^2 + X + 1) : (ZMod 4)[X])*X) := by
    rw [pow_mul,dbl,two_term _ _ zero]
    simp only [map_pow,map_mul,map_add,map_natCast,map_ofNat,map_one]
    ring
  have absorb (Q : (ZMod 4)[X]) : 2*(Q*((X^2 + X + 1) : (ZMod 4)[X])*X)*((X^2 + X + 1) : (ZMod 4)[X]) = 2*(Q*expand (ZMod 4) 2 ((X^2 + X + 1) : (ZMod 4)[X])*X) := by
    calc 2*(Q*((X^2 + X + 1) : (ZMod 4)[X])*X)*((X^2 + X + 1) : (ZMod 4)[X]) = 2*Q*X*((X^2 + X + 1) : (ZMod 4)[X])^2 := by ring
         _ = _ := by rw [dbl]; linear_combination (Q*X*(X*((X^2 + X + 1) : (ZMod 4)[X])))*(by change C (4:ZMod 4)=0; rw [show (4:ZMod 4)=0 by decide,map_zero] : (4:(ZMod 4)[X])=0)
  constructor
  · rw [← central_as_coeff]
    rw [pair, coeff_add, coeff_C_mul, coeff_expand_mul' (by decide : 0<2)]
    rw [show 2*(m+1)=2*m+1+1 by omega, coeff_mul_X, even_center]
    rw [central_as_coeff, central_as_coeff]
    linear_combination (↑m+1) * scaled_two m
  · rw [← central_as_coeff]
    rw [pow_succ,pair,add_mul,coeff_add,even_center]
    have e (Q : (ZMod 4)[X]) : C (2*(m+1):ZMod 4) * (Q*((X^2 + X + 1) : (ZMod 4)[X])*X)*((X^2 + X + 1) : (ZMod 4)[X]) =
        C (2*(m+1):ZMod 4) * ((Q*expand (ZMod 4) 2 ((X^2 + X + 1) : (ZMod 4)[X]))*X) := by
      rw [map_mul,map_ofNat,map_add,map_natCast,map_one]
      linear_combination ((m:(ZMod 4)[X])+1)*absorb Q
    rw [e, ←map_mul, ←pow_succ,coeff_C_mul,coeff_mul_X, coeff_expand_mul' (by decide : 0<2)]
    rw [central_as_coeff]
    linear_combination (↑m+1) * scaled_two (m+1)

private theorem twice_bit (a : ℕ) : (2:ZMod 4)*a=2*(a%2:ℕ) := by
  have h := congrArg (fun t:ℕ => (t:ZMod 4)) (Nat.mod_add_div a 2)
  push_cast at h
  calc 2*(a:ZMod 4)=2*((a%2:ℕ)+2*((a/2:ℕ):ZMod 4)) := by rw [h]
       _ = 2*(a%2:ℕ)+4*((a/2:ℕ):ZMod 4) := by ring
       _ = _ := by rw [show (4:ZMod 4)=0 by decide,zero_mul,add_zero]

theorem binary_residue (N : ℕ) : (centralTrinomial N : ZMod 4) =
    1+2*((Nat.digits 2 (N/2)).sum : ℕ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<2
    · rcases (show N=0 ∨ N=1 by omega) with rfl|rfl <;> decide
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_one_of_ne_zero (show N/2≠0 by omega)
    have ih' := ih (m+1) (by omega)
    obtain ⟨a,b⟩ := binary_step m
    have value : (centralTrinomial N : ZMod 4)=centralTrinomial (m+1)+2*(m+1) := by
      rcases (show N=2*(m+1) ∨ N=2*(m+1)+1 by omega) with h|h
      · simpa only [h] using a
      · simpa only [h] using b
    rw [value,hm, Nat.digits_eq_cons_digits_div (by decide : 1<2) (by omega), List.sum_cons, Nat.cast_add,ih']
    have hbit := twice_bit (m+1)
    push_cast at hbit
    linear_combination hbit

theorem binary_square_test {n a : ℕ} (eqn : centralTrinomial n=a^2) :
    (Nat.digits 2 (n/2)).sum%2=0 := by
  let s := (Nat.digits 2 (n/2)).sum
  have res := binary_residue n
  rw [eqn,Nat.cast_pow] at res
  have bit := twice_bit s
  change (a:ZMod 4)^2=1+2*(s:ZMod 4) at res
  rw [bit] at res
  by_contra hn
  have one : s%2=1 := by change ¬s%2=0 at hn; omega
  rw [one] at res
  exact (show ∀ u:ZMod 4, u^2≠1+2*(1:ℕ) by decide) _ res

theorem lucas_step {p : ℕ} (hp : p.Prime) (n r : ℕ) (hr : r < p) :
    (centralTrinomial (p*n+r) : ZMod p) =
      (centralTrinomial r : ZMod p) * (centralTrinomial n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^2+X+1
  have hF : F^p=expand (ZMod p) p F := by
    simp only [F, add_pow_char, map_add, map_pow, expand_X, map_one, one_pow]
    ring
  have deg : F.natDegree ≤ 2 := by
    change (X^2+X+1 : (ZMod p)[X]).natDegree ≤ 2
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have dg : (F^r).natDegree ≤ 2*r :=
    (natDegree_pow_le.trans (Nat.mul_le_mul_left r deg)).trans_eq (Nat.mul_comm r 2)
  rw [←central_as_coeff, ←central_as_coeff, ←central_as_coeff]
  change (F^(p*n+r)).coeff _ = (F^r).coeff r * (F^n).coeff n
  rw [pow_add,pow_mul,hF,←map_pow,coeff_mul]
  rw [sum_eq_single (p*n,r), coeff_expand_mul' hp.pos, mul_comm]
  · intro ab hab hne
    obtain ⟨s,t⟩ := ab
    simp only [mem_antidiagonal] at hab
    by_cases bound : t ≤ 2*r
    · rw [coeff_expand hp.pos]
      split_ifs with h
      · obtain ⟨j,rfl⟩ := h
        have eq : j=n := by
          rcases lt_trichotomy j n with h|h|h
          · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at hh
            omega
          · exact h
          · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at hh
            omega
        subst j
        have : t=r := by omega
        exact False.elim (hne (by simp [this]))
      · rw [zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (F^r).natDegree<t),mul_zero]
  · simp

theorem digit_product {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (centralTrinomial n : ZMod p) =
      ((p.digits n).map (fun r => (centralTrinomial r : ZMod p))).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; simp [centralTrinomial]
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn,List.map_cons,List.prod_cons,
      ← ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)]
    have z := lucas_step hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    simpa only [Nat.div_add_mod] using z

/-- The digit product of a perfect power is an e-th power in every residue
field; for units the group order makes this an explicit computation. -/
theorem power_test {n b e p : ℕ} (hp : p.Prime) (eqn : centralTrinomial n=b^e) :
    let z := ((p.digits n).map (fun r => (centralTrinomial r : ZMod p))).prod
    z=0 ∨ z^((p-1)/(e.gcd (p-1)))=1 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [←digit_product hp, eqn, Nat.cast_pow]
  by_cases h : (b:ZMod p)^e=0
  · exact Or.inl h
  right
  by_cases he : e=0
  · simp [he]
  have hb : (b:ZMod p)≠0 := fun hz => h (by rw [hz,zero_pow he])
  let g := e.gcd (p-1)
  have h1 : g*(e/g)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*((p-1)/g)=p-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have mul : e*((p-1)/g)=(p-1)*(e/g) := by
    calc e*((p-1)/g) = (g*(e/g))*((p-1)/g) := congrArg (·*((p-1)/g)) h1.symm
         _ = (g*((p-1)/g))*(e/g) := by ring
         _ = _ := by rw [h2]
  rw [←pow_mul,mul,pow_mul,ZMod.pow_card_sub_one_eq_one hb,one_pow]


/-- The 3-adic unit branch, identified from the index alone. -/
def H1 : Prop := ∀ n b e : ℕ, 0<n → 1<e →
    ¬3∣(n+2)*(n.centralBinom/(n+1)) →
    (Even e → (Nat.digits 2 ((n+1)/2)).sum%2=0) →
    (∀ p : ℕ, p.Prime → p ≤ 10000 →
      let z := ((p.digits (n+1)).map (fun r => (centralTrinomial r : ZMod p))).prod
      z=0 ∨ z^((p-1)/((e:ℕ).gcd (p-1)))=1) → centralTrinomial (n+1) ≠ b^e

/-- The branch with at least three factors of 3, also identified from the index. -/
def H2 : Prop := ∀ n b e : ℕ, 0<n → 1<e →
    27∣(n+2)*(n.centralBinom/(n+1)) →
    (Even e → (Nat.digits 2 ((n+1)/2)).sum%2=0) →
    (∀ p : ℕ, p.Prime → p ≤ 10000 →
      let z := ((p.digits (n+1)).map (fun r => (centralTrinomial r : ZMod p))).prod
      z=0 ∨ z^((p-1)/((e:ℕ).gcd (p-1)))=1) → centralTrinomial (n+1) ≠ b^e

/-- At exact 3-adic valuation two there is only a normalized square problem.
The parity-dependent residue discards one of the two unit residues modulo 3. -/
def H3 : Prop := ∀ n a : ℕ, 0<n →
    ((n+2)*(n.centralBinom/(n+1)))%27 = (if (n+1)%2=0 then 9 else 18) →
    (Nat.digits 2 ((n+1)/2)).sum%2=0 →
    (∀ p : ℕ, p.Prime → p ≤ 10000 →
      let z := ((p.digits (n+1)).map (fun r => (centralTrinomial r : ZMod p))).prod
      z=0 ∨ z^((p-1)/((2:ℕ).gcd (p-1)))=1) → centralTrinomial (n+1)/9 ≠ a^2

theorem main : H1 → H2 → H3 → OMA.R_mo_491563_R1.H1 := by
  intro unit deep square N b e hN he eqn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  have hn : 0<n := by omega
  have binary : Even e → (Nat.digits 2 ((n+1)/2)).sum%2=0 := by
    rintro ⟨k,rfl⟩
    apply binary_square_test (a := b^k)
    simpa only [pow_add,pow_two] using eqn
  by_cases hp : 3∣(n+2)*(n.centralBinom/(n+1))
  · by_cases hd : 27∣(n+2)*(n.centralBinom/(n+1))
    · exact deep n b e hn he hd binary (fun _ pr _ => power_test pr eqn) eqn
    have three : 3∣b^e := eqn ▸ (exact_test n 3 (by decide)).mpr hp
    have hb : 3∣b := Nat.prime_three.dvd_of_dvd_pow three
    have e2 : e=2 := by
      by_contra hh
      have le : 3≤e := by omega
      apply hd
      apply (exact_test n 27 (dvd_refl _)).mp
      rw [eqn]
      exact (show 27 ∣ b^3 from pow_dvd_pow_of_dvd hb 3).trans (pow_dvd_pow _ le)
    subst e
    have r := square_residue n b hb hd eqn
    obtain ⟨a,rfl⟩ := hb
    apply square n a hn r (binary (by decide)) (fun _ pr _ => power_test pr eqn)
    rw [eqn, mul_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0<9)

  · exact unit n b e hn he hp binary (fun _ pr _ => power_test pr eqn) eqn

end OMA.R_mo_491563_R1_H1_R3
