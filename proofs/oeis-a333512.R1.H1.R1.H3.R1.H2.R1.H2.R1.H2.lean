import OMAReductions.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a333512.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a333512.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ n B k : ℕ, n.Prime → 11 ≤ B → 5 ≤ k →     (B+2)^(2*k) ≤ n → n < (B-1)^(2*k+1) → 4*k^2+6*k < B →     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     a=c+1 →     2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →     2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →     B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →     B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →     ¬ ∀ i < 4, (Nat.digits (B-1+i) n).reverse = Nat.digits (B-1+i) n

open Finset
open OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1


-- Adapt my MO 268590 proof #382604 to the smaller 4k²+6k threshold.
-- Adapt the reciprocal polynomial calculation of @kumagi (PR #382100)
-- to track both signs on the same list of digits.
private def EvalAt (b k : ℕ) (x : ℤ) (l : List ℕ) (s : ℤ) : Prop :=
  ∃ t : ℤ, (1-(k:ℤ)*x*(b-x))*((Nat.ofDigits b l : ℕ):ℤ)=s+((b:ℤ)-x)^2*t

private lemma wrapEval {b k a : ℕ} {m : List ℕ} {x s : ℤ} (hx : x^2=1)
    (hm : m.length=2*k+1) (e : EvalAt b k x m s) :
    EvalAt b (k+1) x (a::(m++[a])) (2*a+x*s) := by
  let B := (b:ℤ)-x
  have hb : (b:ℤ)=B+x := by unfold B; ring
  obtain ⟨t,e⟩ := e
  change (1-(k:ℤ)*x*B)*_=s+B^2*t at e
  obtain ⟨z,hz⟩ := even_power B x hx (k+1)
  let K : ℤ := k+1
  have coeff : (1-K*x*B)*(B+x) = x*(1-k*x*B)-K*x*B^2 := by
    unfold K
    linear_combination -B*hx
  have ends : (1-K*x*B)*(1+(B+x)^(2*(k+1))) =
      2+B^2*((1-K*x*B)*z-2*K^2) := by
    rw [hz]
    push_cast
    unfold K
    linear_combination -2*((k:ℤ)+1)^2*B^2*hx
  refine ⟨(a:ℤ)*((1-K*x*B)*z-2*K^2)+x*t-K*x*Nat.ofDigits b m,?_⟩
  have form : ((Nat.ofDigits b (a::(m++[a])) : ℕ):ℤ) =
      a*(1+(B+x)^(2*(k+1)))+(B+x)*Nat.ofDigits b m := by
    rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,hm]
    push_cast
    rw [hb,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
    ring
  rw [form, Nat.cast_succ]
  change (1-K*x*B)*_ = 2*a+x*s+B^2*_
  linear_combination (a:ℤ)*ends + ((Nat.ofDigits b m : ℕ):ℤ)*coeff + x*e

private lemma bothSigns {b k : ℕ} {l : List ℕ} (hl : l.length=2*k+1)
    (hp : l.reverse=l) (bound : ∀ a ∈ l, a < b) :
    ∃ s t : ℤ, EvalAt b k 1 l s ∧ EvalAt b k (-1) l t ∧
      0 ≤ s+t ∧ s+t ≤ 2*(k+1)*((b:ℤ)-1) ∧
      0 ≤ s-t ∧ s-t ≤ 2*k*((b:ℤ)-1) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    have h := bound a (by simp)
    refine ⟨a,a,⟨0,by simp⟩,⟨0,by simp⟩,?_⟩
    push_cast
    constructor <;> [omega; constructor <;> [linarith; simp]]
  | succ k ih =>
    obtain ⟨a,m,rfl,hm,pm⟩ := peel hl hp
    obtain ⟨s,t,es,et,lo,hi,lo',hi'⟩ := ih hm pm (fun v hv => bound v (by simp [hv]))
    have ha := bound a (by simp)
    refine ⟨_,_,wrapEval (by decide) hm es,wrapEval (by decide) hm et,?_⟩
    push_cast
    have h : (a:ℤ) ≤ b-1 := by omega
    have h' : 0 ≤ (a:ℤ) := by positivity
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma coupled {b k n : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k) (hn : 0<n)
    (hl : (Nat.digits b n).length=2*k+1) (hp : (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ s t u v : ℤ,
      (1-(k:ℤ)*(b-1:ℤ))*n=s+((b:ℤ)-1)^2*u ∧
      (1+(k:ℤ)*(b+1:ℤ))*n=t+((b:ℤ)+1)^2*v ∧
      0 ≤ s ∧ s ≤ (2*k+1)*((b:ℤ)-1) ∧
      -(k:ℤ)*(b-1:ℤ) ≤ t ∧ t ≤ (k+1)*((b:ℤ)-1) ∧
      4*((n/b%b:ℕ):ℤ) ≤ s-t ∧ s-t ≤ 4*((n/b%b:ℕ):ℤ)+2*(k-2:ℤ)*(b-1:ℤ) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1+1 := ⟨k-2,by omega⟩
  obtain ⟨a,m,e,hm,pm⟩ := peel hl hp
  obtain ⟨d,l,rfl,hll,pl⟩ := peel hm pm
  have bound : ∀ x ∈ a::((d::(l++[d]))++[a]), x < b := by
    rw [← e]
    exact fun x hx => Nat.digits_lt_base (by omega) hx
  have ha := bound a (by simp)
  have hd := bound d (by simp)
  have he : n/b%b=d := by
    have nd : n/b ≠ 0 := by
      have := (Nat.lt_digits_length_iff (by omega : 1<b) n).mp (by omega : 1 < (Nat.digits b n).length)
      rw [pow_one] at this
      exact Nat.ne_of_gt (Nat.div_pos this (by omega))
    rw [Nat.digits_eq_cons_digits_div (by omega) (by omega),Nat.digits_eq_cons_digits_div (by omega) nd] at e
    exact (List.cons.inj (List.cons.inj e).2).1
  obtain ⟨s,t,es,et,lo,hi,lo',hi'⟩ := bothSigns (b:=b) hll pl (fun x hx => bound x (by simp [hx]))
  have ex := wrapEval (a:=a) (by decide) hm (wrapEval (a:=d) (by decide) hll es)
  have ey := wrapEval (a:=a) (by decide) hm (wrapEval (a:=d) (by decide) hll et)
  rw [← e] at ex ey
  obtain ⟨u,eu⟩ := ex
  obtain ⟨v,ev⟩ := ey
  simp only [Nat.ofDigits_digits,mul_one,mul_neg,sub_neg_eq_add,neg_mul] at eu ev
  refine ⟨_,_,u,v,eu,ev,?_⟩
  rw [he]
  push_cast
  have h1 : (a:ℤ) ≤ b-1 := by omega
  have h2 : (d:ℤ) ≤ b-1 := by omega
  have h3 : 0 ≤ (a:ℤ) := by positivity
  have h4 : 0 ≤ (d:ℤ) := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
private lemma trailingPair (n q : ℕ) :
    ∃ w : ℤ, (n:ℤ) = ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q%q:ℕ):ℤ) + (q:ℤ)^2*w := by
  refine ⟨((n/q/q:ℕ):ℤ), ?_⟩
  have a : ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q:ℕ):ℤ) = n := by exact_mod_cast Nat.mod_add_div n q
  have b : ((n/q%q:ℕ):ℤ) + (q:ℤ)*((n/q/q:ℕ):ℤ) = ((n/q:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/q) q
  linear_combination -a - (q:ℤ)*b


private lemma liftPair {q n k : ℕ} {x S W : ℤ}
    (h : (1-(k:ℤ)*x*q)*n=S+(q:ℤ)^2*W) :
    ∃ j : ℤ, S = ((n%q:ℕ):ℤ) + (q:ℤ)*(((n/q%q:ℕ):ℤ)-k*x*((n%q:ℕ):ℤ)+q*j) := by
  obtain ⟨w,ew⟩ := trailingPair n q
  refine ⟨w-(k:ℤ)*x*((n/q%q:ℕ):ℤ)-(k:ℤ)*x*q*w-W,?_⟩
  linear_combination -h + (1-(k:ℤ)*x*q)*ew

private lemma normLift {A Q S L j k : ℤ} (hQ : 10*k+10<Q) (hk : 4 ≤ k)
    (ha : 0 ≤ A) (hb : A<Q) (lo : -k*Q ≤ S) (hi : S ≤ (2*k+1)*Q)
    (l : -3*Q ≤ 4*L) (r : 4*L ≤ 3*Q)
    (e : S = A+Q*(L+Q*j)) : S = A+Q*L := by
  have hq : 0 < Q := by omega
  rcases lt_trichotomy j 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hq.le
    have g : L+Q*j ≤ -k-1 := by omega
    linarith only [e,lo,hb,mul_le_mul_of_nonneg_left g hq.le]
  · simp [h] at e
    exact e
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hq.le
    have g : 2*k+2 ≤ L+Q*j := by omega
    linarith only [e,hi,ha,hq,mul_le_mul_of_nonneg_left g hq.le]

private def oddWeight (Q k A C v t : ℤ) : ℤ :=
  A-C+Q*(v-k*A)-(Q+2)*(t+k*C-(Q+2))

private lemma combine {b k n : ℕ} (hk : 4 ≤ k) (hb : 10*k+10<b) (hn : 0<n)
    (hl : (Nat.digits (b+1) n).length=2*k+1)
    (hp : (Nat.digits (b+1) n).reverse=Nat.digits (b+1) n)
    (ha : b ≤ 4*k*(n%b) ∧ 4*k*(n%b) ≤ 3*b)
    (hc : b+2 ≤ 4*k*(n%(b+2)) ∧ 4*k*(n%(b+2)) ≤ 3*(b+2)) :
    let d := oddWeight b k (n%b:ℕ) (n%(b+2):ℕ) (n/b%b:ℕ) (n/(b+2)%(b+2):ℕ)
    4*((n/(b+1)%(b+1):ℕ):ℤ) ≤ d ∧
      d ≤ 4*((n/(b+1)%(b+1):ℕ):ℤ)+2*(k-2:ℤ)*b := by
  obtain ⟨s,t,u,v,es,et,ls,hs,lt,ht,lo,hi⟩ := coupled (by omega) hk hn hl hp
  simp only [Nat.cast_add,Nat.cast_one] at es et hs lt ht hi
  rw [add_sub_cancel_right] at es hs lt ht hi
  obtain ⟨i,ei⟩ := liftPair (x:=1) (q:=b) (k:=k) (W:=u) (S:=s) (n:=n) (by simpa using es)
  obtain ⟨j,ej⟩ := liftPair (x:= -1) (q:=b+2) (k:=k) (W:=v) (S:=t) (n:=n) (by
    push_cast
    convert et using 1 <;> ring)
  have a0 := Nat.mod_lt n (by omega : 0<b)
  have a1 := Nat.mod_lt (n/b) (by omega : 0<b)
  have c0 := Nat.mod_lt n (by omega : 0<b+2)
  have c1 := Nat.mod_lt (n/(b+2)) (by omega : 0<b+2)
  have a : (b:ℤ) ≤ 4*k*((n%b:ℕ):ℤ) ∧ 4*k*((n%b:ℕ):ℤ) ≤ 3*b := by exact_mod_cast ha
  have c : (b:ℤ)+2 ≤ 4*k*((n%(b+2):ℕ):ℤ) ∧ 4*k*((n%(b+2):ℕ):ℤ) ≤ 3*(b+2:ℤ) := by exact_mod_cast hc
  rw [mul_one] at ei
  have s' := normLift (k:=k) (by omega) (by omega) (by omega) (by omega)
    (by nlinarith only [ls,show 0 ≤ (k:ℤ)*b by positivity]) hs
    (by linarith only [a.2, show 0 ≤ ((n/b%b:ℕ):ℤ) by positivity])
    (by linarith only [a.1,show ((n/b%b:ℕ):ℤ)<b by omega]) ei
  have et' : t = ((n%(b+2):ℕ):ℤ) + ((b:ℤ)+2)*
      ((((n/(b+2)%(b+2):ℕ):ℤ)+k*((n%(b+2):ℕ):ℤ)-(b+2:ℤ))+(b+2:ℤ)*(j+1)) := by
    simp only [Nat.cast_add,Nat.cast_ofNat] at ej
    linarith only [ej]
  have t' := normLift (k:=k) (by omega) (by omega) (by omega) (by omega)
    (by linarith only [lt,show 0 ≤ (k:ℤ) by positivity])
    (by linarith only [ht,show 0 ≤ (k:ℤ)*b by positivity,show 0 ≤ (k:ℤ) by positivity])
    (by linarith only [c.1,show 0 ≤ ((n/(b+2)%(b+2):ℕ):ℤ) by positivity])
    (by linarith only [c.2,show ((n/(b+2)%(b+2):ℕ):ℤ)<b+2 by omega]) et'
  dsimp only [oddWeight]
  constructor <;> linarith only [s',t',lo,hi]

private lemma rise2 (Q : ℤ) (h : 2 ≤ Q) (p : ℕ) :
    (2*Q^2 + 2*(p:ℤ)*Q + (p:ℤ)*(p+1))*(Q-1)^p ≤ 2*Q^2*Q^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ Q p,pow_succ (Q-1) p]
    push_cast
    have hq : 0 ≤ Q := by omega
    have hh : 0 ≤ Q-1 := by omega
    linarith only [mul_le_mul_of_nonneg_right ih hq,
      show 0 ≤ ((p:ℤ)+1)*(p+2)*(Q-1)^p by positivity]

private lemma fall2 (Q : ℤ) (h : 2 ≤ Q) (p : ℕ) :
    (2*Q^3 - 2*(p:ℤ)*Q^2 + (p:ℤ)*(p+1)*(Q-p))*(Q+1)^p ≤ 2*Q^3*Q^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ Q p,pow_succ (Q+1) p]
    push_cast
    have hq : 0 ≤ Q := by omega
    linarith only [mul_le_mul_of_nonneg_right ih hq,
      show 0 ≤ (2*(p:ℤ)*(p+1)*Q + ((p:ℤ)+1)^2*(p+2))*(Q+1)^p by positivity]

private lemma compareFloors {Q W n p : ℕ} (_hq : 0<Q) (hw : 0<W)
    (A C : ℤ) (hc : 0<C)
    (h : A*(W:ℤ)^p ≤ C*(Q:ℤ)^p) :
    A*((n/Q^p:ℕ):ℤ) < C*(((n/W^p:ℕ):ℤ)+1) := by
  have lo : ((n/Q^p:ℕ):ℤ)*(Q:ℤ)^p ≤ n := by exact_mod_cast Nat.div_mul_le_self n (Q^p)
  have hi : (n:ℤ) < (((n/W^p:ℕ):ℤ)+1)*(W:ℤ)^p := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0<W^p)).mp (Nat.lt_succ_self (n/W^p))
  apply (mul_lt_mul_iff_left₀ (by positivity : 0<(W:ℤ)^p)).mp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ((n/Q^p:ℕ):ℤ) by positivity),
    mul_lt_mul_of_pos_left (lo.trans_lt hi) hc]

private lemma leftMove {Q k a s v : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k<Q)
    (ha : Q ≤ 2*k*a+3*k) (hs : Q ≤ 2*s+k+2) (hs0 : 0 ≤ s)
    (h : (2*Q^2+2*(2*k-1)*Q+(2*k-1)*(2*k))*(s+Q*a) <
      2*Q^2*(v+(Q-1)*(a+1)+1)) :
    s+2*k-(Q-2*k*a)-1 ≤ v := by
  have hq : 0 < Q := by nlinarith
  have pp : 0 ≤ 2*k-1 := by omega
  have small : (2*k-1)*(Q-2*s+Q-2*k*a) ≤ 2*Q := by
    have h1 : Q-2*s+Q-2*k*a ≤ 4*k+2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 pp,hb,hk,sq_nonneg k]
  by_contra! bad
  have e : v ≤ s+2*k-(Q-2*k*a)-2 := by omega
  linarith only [h,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Q^2),
    mul_le_mul_of_nonneg_left small hq.le,show 0 ≤ (2*k-1)*(2*k)*s by positivity]

private lemma rightMove {Q k c t u : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k<Q)
    (he : 0 ≤ Q-2*k*c) (hc : Q ≤ 2*k*c+3*k) (ht : 2*t ≤ Q+3*k+2) (ht0 : 0 ≤ t)
    (h : (2*Q^3-2*(2*k-1)*Q^2+(2*k-1)*(2*k)*(Q-(2*k-1)))*(t+Q*c) <
      2*Q^3*(u+(Q+1)*(c-1)+1)) :
    t+Q-2*k*c-1 ≤ u := by
  have hq : 0 < Q := by nlinarith
  have pp : 0 ≤ 2*k-1 := by omega
  have small : (2*k-1)*(2*t-Q+Q-2*k*c+(2*k-1)) ≤ 4*Q := by
    have h1 : 2*t-Q+Q-2*k*c+(2*k-1) ≤ 8*k+1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 pp,hb,hk,sq_nonneg k]
  have hqc : 0 ≤ Q-(2*k-1) := by nlinarith
  by_contra! bad
  have e : u ≤ t+Q-2*k*c-2 := by omega
  linarith only [h,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Q^3),
    mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ Q^2),
    show 0 ≤ (2*k-1)*(2*k)*(Q-(2*k-1))*t by positivity,
    show 0 ≤ (2*k-1)^2*(Q-2*k*c)*Q by positivity]

private lemma conflict {B k a s t v u : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k<B)
    (ha : 2*k*a ≤ B+k) (hs : 2*s ≤ B+3*k+2) (ht : B+1 ≤ 2*t+k+2)
    (hv : s+2*k-(B-2*k*a)-1 ≤ v)
    (hu : t+(B+1)-2*k*(a-1)-1 ≤ u)
    (d1 : oddWeight (B-1) k (a+1) (a-1) v t ≤ 4*s+2*(k-2)*(B-1))
    (d2 : 4*t ≤ oddWeight B k a (a-2) s u) : False := by
  have h : 10*k+20 < B := by nlinarith
  unfold oddWeight at d1 d2
  linarith only [h,hk,ha,hs,ht,d1,d2,mul_le_mul_of_nonneg_left hv (show 0 ≤ B-1 by omega),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ B+2 by omega)]

private lemma moveBoth {Q W k n : ℕ} (hk : 4 ≤ k) (hb : 4*k^2+6*k<Q)
    (hW : Q=W+1)
    (top : ∀ D, W ≤ D → D ≤ Q+2 → n/D^(2*k-1)=n/D%D+D*(n%D))
    (hA : n%W=n%Q+1) (hac : n%Q=n%(Q+1)+1) (hcz : n%(Q+1)=n%(Q+2)+1)
    (ha : 2*k*(n%Q) ≤ Q+k) (ha' : Q ≤ 2*k*(n%Q)+3*k)
    (hc : Q+1 ≤ 2*k*(n%(Q+1))+3*k)
    (hs : Q ≤ 2*(n/Q%Q)+k+2) (ht : 2*(n/(Q+1)%(Q+1)) ≤ Q+1+3*k+2) :
    let a := ((n%Q:ℕ):ℤ)
    let s := ((n/Q%Q:ℕ):ℤ)
    let t := ((n/(Q+1)%(Q+1):ℕ):ℤ)
    let v := ((n/W%W:ℕ):ℤ)
    let u := ((n/(Q+2)%(Q+2):ℕ):ℤ)
    s+2*k-(Q-2*k*a:ℤ)-1 ≤ v ∧ t+(Q+1:ℤ)-2*k*(a-1)-1 ≤ u := by
  intro a s t v u
  have q : 2 < Q := by nlinarith
  have q' : 0 < W := by omega
  have big : 4*(k:ℤ)^2+6*k<Q := by exact_mod_cast hb
  have hQ : (W:ℤ)=(Q:ℤ)-1 := by omega
  have hAC : ((n%(Q+1):ℕ):ℤ) = a-1 := by unfold a; omega
  have hCZ : ((n%(Q+2):ℕ):ℤ) = a-1-1 := by unfold a; omega
  have hp : ((2*k-1:ℕ):ℤ) = 2*k-1 := by omega
  have hca : (Q:ℤ)+1 ≤ 2*k*(a-1)+3*k := by rw [← hAC]; exact_mod_cast hc
  constructor
  · apply leftMove (by omega : 4 ≤ (k:ℤ)) big (by unfold a; exact_mod_cast ha')
      (by unfold s; exact_mod_cast hs) (by unfold s; positivity)
    have e := rise2 Q (by omega) (2*k-1)
    rw [← hQ] at e
    have f := compareFloors (n:=n) (by omega) q' _ _ (by positivity) e
    rw [top Q (by omega) (by omega),top W le_rfl (by omega),hA] at f
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hp,hQ] at f
    unfold a s v
    linarith only [f]
  · have hae : 2*(k:ℤ)*a ≤ Q+k := by unfold a; exact_mod_cast ha
    apply rightMove (by omega : 4 ≤ (k:ℤ)) (show 4*(k:ℤ)^2+6*k<Q+1 by omega)
      (by linarith) hca (by unfold t; exact_mod_cast ht) (by unfold t; positivity)
    have e := fall2 (↑(Q+1:ℕ)) (by omega) (2*k-1)
    rw [show ((Q+1:ℕ):ℤ)+1 = ((Q+2:ℕ):ℤ) by omega] at e
    have f := compareFloors (n:=n) (by omega) (by omega) _ _ (by positivity) e
    rw [top (Q+1) (by omega) (by omega),top (Q+2) (by omega) le_rfl] at f
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,hp,hAC,hCZ] at f
    unfold t u
    linarith only [f]


-- First-order exterior transfers from @kumagi #382100. Here k ≥ 5
-- already gives 20k < B, so the same argument works with this cutoff.
private lemma transfer {q n h : ℕ} (hq : 2 ≤ q) :
    let f := n/q^h
    let g := n/(q+1)^h
    g*(q+h) < (f+1)*q ∧ f*q < (g+1)*q+h*f := by
  intro f g
  have lo : f*q^h ≤ n := Nat.div_mul_le_self _ _
  have lo' : g*(q+1)^h ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (f+1)*q^h := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hi' : n < (g+1)*(q+1)^h :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=q^h)
    linarith only [Nat.mul_le_mul_left g (rise q h),
      Nat.mul_lt_mul_of_pos_left (lo'.trans_lt hi) (by omega : 0<q)]
  · apply Nat.lt_of_mul_lt_mul_right (a:=(q+1)^h)
    linarith only [Nat.mul_le_mul_left f (spread q h),
      Nat.mul_lt_mul_of_pos_left (lo.trans_lt hi') (by omega : 0<q)]

private lemma exterior {q n h : ℕ} (hq : 2 ≤ q)
    :
    let x := n/q^h
    let z := n/(q+1)^h
    z*(q+h) < (n/q^(h+1)+1)*q*q ∧ n/q^(h+1)*q < z+1+h*(n/q^(h+1)) ∧
    (h+1)*(n/(q+1)^(h+1)) + q*(n/(q+1)^(h+1)) ≤ x ∧
    x*q < (n/(q+1)^(h+1)+1)*(q+1)*q+h*x := by
  have gt := transfer (n:=n) (h:=h) hq
  dsimp only at gt
  have low (b : ℕ) (_hb : 0<b) : n/b^(h+1)*b ≤ n/b^h := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have high (b : ℕ) (hb : 0<b) : n/b^h < (n/b^(h+1)+1)*b := by
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  dsimp only
  refine ⟨gt.1.trans_le (Nat.mul_le_mul_right _ (high q (by omega))),?_,?_,?_⟩
  · by_cases hs : h ≤ q
    · apply Nat.lt_of_mul_lt_mul_right (a:=q)
      have t := Nat.mul_le_mul_left (q-h) (low q (by omega))
      have e := congrArg (fun y => y * (n/q^(h+1)*q)) (Nat.sub_add_cancel hs)
      have f := congrArg (fun y => y * (n/q^h)) (Nat.sub_add_cancel hs)
      linarith only [gt.2,t,e,f]
    · have t := Nat.mul_le_mul_right (n/q^(h+1)) (show q ≤ h by omega)
      linarith [Nat.zero_le (n/(q+1)^h)]
  · have t := Nat.mul_le_mul_right (q+h) (low (q+1) (by omega))
    have m := Nat.zero_le (h*(n/(q+1)^(h+1)))
    have e : (h+1)*(n/(q+1)^(h+1)) + q*(n/(q+1)^(h+1)) < n/q^h+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=q)
      linarith only [t,m,gt.1]
    omega
  · exact gt.2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ (high (q+1) (by omega))) _)

private lemma profile {k B x a c z s t m : ℤ} (hk : 5 ≤ k) (hb : 4*k^2+6*k<B)
    (ha : a<B) (h : a=c+1) (hm : m=1 ∨ m=2)
    (wa : 2*k*a-k ≤ m*B) (wc : m*(B+1) ≤ 2*k*c+3*k)
    (sl : m*B-k-2 ≤ 2*s) (su : 2*s ≤ B+3*k+2 ∨ s<B ∧ m=2)
    (tl : 0 ≤ t) (tu : 2*t ≤ (2-m)*(B+1)+3*k+2)
    (l : (s+B*a)*(B-1+(2*k-1)) < (x+1)*(B-1)*(B-1))
    (u : x*(B-1) < s+B*a+1+(2*k-1)*x)
    (v : (2*k-1+1)*z+(B+1)*z ≤ t+(B+1)*c)
    (w : (t+(B+1)*c)*(B+1) <
      (z+1)*(B+1+1)*(B+1)+(2*k-1)*(t+(B+1)*c)) :
    x=a+(2*m-1) ∧ z+m=c := by
  have big : 20*k < B := by nlinarith
  have large : k^2 < B := by nlinarith
  have lb : m*(B+1)-k ≤ 2*k*a := by rw [h]; linarith
  have bpos : 0 < B := by omega
  have xs : a+(2*m-1) ≤ x := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show x+1 ≤ a+(2*m-1) by omega)
      (sq_nonneg (B-1))
    have A := mul_le_mul_of_nonneg_right lb bpos.le
    have S := mul_le_mul_of_nonneg_right sl (show 0 ≤ B-1+(2*k-1) by omega)
    have kb := mul_le_mul_of_nonneg_right hk bpos.le
    have bb := mul_le_mul_of_nonneg_right big.le bpos.le
    rcases hm with rfl|rfl <;> linarith only [L,A,S,l,ha,large,big,hk,kb,bb]
  have xu : x ≤ a+(2*m-1) := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show a+2*m ≤ x by omega)
      (show 0 ≤ B-2*k by omega)
    rcases hm with rfl|rfl <;> rcases su with h'|⟨h',e⟩ <;> linarith
  have zs : c ≤ z+m := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show z+1+m ≤ c by omega)
      (show 0 ≤ (B+1+1)*(B+1) by positivity)
    have A := mul_le_mul_of_nonneg_right (show 2*k*c ≤ m*(B+1+1) by
      rw [h] at wa; linarith [show 0 ≤ m by omega]) (show 0 ≤ B+1 by omega)
    have T := mul_nonneg tl (show 0 ≤ B+1-(2*k-1) by omega)
    linarith only [L,A,T,w]
  have zu : z+m ≤ c := by
    by_contra! no
    have L := mul_le_mul_of_nonneg_right (show c+1-m ≤ z by omega)
      (show 0 ≤ B+1+2*k by omega)
    rcases hm with rfl|rfl <;> linarith only [L,v,wc,tu,big,hk]
  omega

private lemma outside {B n k : ℕ} (hb : 3 ≤ B) (hk : 5 ≤ k)
    (leading : ∀ D : ℕ, B-1 ≤ D → D ≤ B+2 → n/D^(2*k)=n%D)
    (two : ∀ D : ℕ, B ≤ D → D ≤ B+1 → n/D^(2*k-1)=n/D%D + D*(n%D)) :
    let x : ℤ := (n%(B-1):ℕ)
    let z : ℤ := (n%(B+2):ℕ)
    let a : ℤ := (n%B:ℕ)
    let c : ℤ := (n%(B+1):ℕ)
    let s : ℤ := (n/B%B:ℕ)
    let t : ℤ := (n/(B+1)%(B+1):ℕ)
    (s+B*a)*(B-1+(2*(k:ℤ)-1)) < (x+1)*(B-1)*(B-1) ∧
    x*(B-1) < s+B*a+1+(2*(k:ℤ)-1)*x ∧
    (2*(k:ℤ)-1+1)*z+(B+1)*z ≤ t+(B+1)*c ∧
    (t+(B+1)*c)*(B+1) < (z+1)*(B+1+1)*(B+1)+(2*(k:ℤ)-1)*(t+(B+1)*c) := by
  obtain ⟨l,u,_,_⟩ := exterior (n:=n) (h:=2*k-1) (by omega : 2 ≤ B-1)
  obtain ⟨_,_,v,w⟩ := exterior (n:=n) (h:=2*k-1) (by omega : 2 ≤ B+1)
  rw [show B-1+1=B by omega,two B le_rfl (by omega),show 2*k-1+1=2*k by omega,
    leading (B-1) le_rfl (by omega)] at l u
  rw [two (B+1) (by omega) le_rfl,show 2*k-1+1=2*k by omega,show B+1+1=B+2 by omega,
    leading (B+2) (by omega) le_rfl] at v w
  dsimp only
  rw [show (B:ℤ)-1=((B-1:ℕ):ℤ) by omega,show 2*(k:ℤ)-1=((2*k-1:ℕ):ℤ) by omega]
  refine ⟨by exact_mod_cast l,by exact_mod_cast u,?_,by exact_mod_cast w⟩
  rw [show ((2*k-1:ℕ):ℤ)+1=((2*k:ℕ):ℤ) by omega]
  exact_mod_cast v


private lemma center (n b k : ℕ) (hb : 2 ≤ b) (hk : 5 ≤ k)
    (lo : (b+3)^(2*k) ≤ n) (hi : n < b^(2*k+1)) (big : 4*k^2+6*k < b+1) :
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    a=c+1 →
    2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →
    2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →
    B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →
    B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →
    ¬ ∀ i < 4, (Nat.digits (b+i) n).reverse = Nat.digits (b+i) n := by
  intro B a c s t hac ha ha' hc hc' hs hs' ht ht' all
  change 4*k^2+6*k < B at big
  have h4 : 4 ≤ k := by omega
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have lengths (D : ℕ) (h : b ≤ D) (u : D ≤ b+3) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo)
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi.trans_le (Nat.pow_le_pow_left h _))
    omega

  simp only [one_mul] at ha ha' hc hc' hs hs' ht ht'
  have bp : 10*k+10<b := by unfold B at big; nlinarith
  have top (D : ℕ) (h : b ≤ D) (u : D ≤ B+2) :
      n/D^(2*k-1)=n/D%D+D*(n%D) := by
    have hlen := lengths D h u
    have hpal := all (D-b) (by unfold B at u; omega)
    rw [Nat.add_sub_of_le h] at hpal
    have mid : n/D^(2*k) = n%D := middle (by omega) hn hlen hpal
    have hh := prefix_two (p:=2*k-1) (by omega : 2 ≤ D) hn (by omega) hpal
    rwa [show 2*k-1+1=2*k by omega,mid] at hh
  have leading (D : ℕ) (h : B-1 ≤ D) (e : D ≤ B+2) : n/D^(2*k)=n%D := by
    have hp := all (D-b) (by unfold B at *; omega)
    rw [Nat.add_sub_of_le (show b ≤ D by unfold B at *; omega)] at hp
    exact middle (by unfold B at *; omega) hn (lengths D (by unfold B at *; omega) e) hp
  have two := fun D (h : B ≤ D) (e : D ≤ B+1) => top D (by omega) (by omega)
  obtain ⟨l,u,v,w⟩ := outside (by omega : 3 ≤ B) hk leading two
  have ab : a<B := Nat.mod_lt _ (by omega)
  have ki : (5:ℤ) ≤ k := by omega
  have bi : 4*(k:ℤ)^2+6*k<B := by exact_mod_cast big
  obtain ⟨ex,ez⟩ := profile (m:=1) ki bi (by exact_mod_cast ab) (by exact_mod_cast hac)
    (Or.inl rfl) (by rw [one_mul,sub_le_iff_le_add]; exact_mod_cast ha)
    (by rw [one_mul]; exact_mod_cast hc')
    (by rw [one_mul]; omega)
    (Or.inl (by exact_mod_cast hs')) (by positivity)
    (by rw [show (2:ℤ)-1=1 by decide,one_mul]; exact_mod_cast ht') l u v w
  rw [show B-1=b by omega] at ex
  have hA : n%b=a+1 := by omega
  have hcz : c=n%(b+3)+1 := by change c=n%(B+2)+1; omega
  obtain ⟨hv,hu⟩ := moveBoth h4 big rfl top hA hac hcz ha ha' hc' hs ht'
  have hA' : b ≤ 4*k*(n%b) ∧ 4*k*(n%b) ≤ 3*b := by
    rw [hA]
    unfold B at ha ha'
    constructor <;> linarith
  have bp2 : 10*k+10<B := by unfold B; omega
  have ha0 : B ≤ 4*k*a ∧ 4*k*a ≤ 3*B := by constructor <;> linarith
  have hc0 : B+1 ≤ 4*k*c ∧ 4*k*c ≤ 3*(B+1) := by constructor <;> linarith
  have hz0 : B+2 ≤ 4*k*(n%(B+2)) ∧ 4*k*(n%(B+2)) ≤ 3*(B+2) := by
    change c = n%(B+2)+1 at hcz
    rw [hcz] at hc hc'
    have : 10*k+10<B := by unfold B; omega
    constructor <;> linarith
  have d1 := (combine h4 bp hn (lengths B (by omega) (by omega))
    (all 1 (by decide)) hA' hc0).2
  have d2 := (combine (b:=B) h4 (by omega) hn (lengths (B+1) (by omega) (by omega))
    (all 2 (by decide)) ha0 hz0).1
  have hca : ((n%(B+1):ℕ):ℤ) = (a:ℤ)-1 := by change a=n%(B+1)+1 at hac; omega
  have hza : ((n%(B+2):ℕ):ℤ) = (a:ℤ)-2 := by change c=n%(B+2)+1 at hcz; omega
  apply conflict (B:=B) (a:=a) (k:=k) (by omega) (by exact_mod_cast big)
    (by exact_mod_cast ha) (by exact_mod_cast hs') (by exact_mod_cast ht) hv hu
  · rw [show (B:ℤ)-1=b by omega,← show ((n%b:ℕ):ℤ)=(a:ℤ)+1 by exact_mod_cast hA,← hca]
    exact d1
  · rw [← hza]
    exact d2

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n B k _ hb hk lo hi big
  cases B with
  | zero => omega
  | succ b => exact center n b k (by omega) hk lo hi big
