import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1_H2_R3

-- Step mo-268590.R1.H1.R1.H3.R1.H2.R3.H1: hypothesis H1 of reduction mo-268590.R1.H1.R1.H3.R1.H2.R3
-- Credit: @amp2600
-- H1 := ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →     let B := b+1     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →     n%b=a+1 → a=c+1 → c=n%(b+3)+1 →     2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →     2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →     B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →     B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →     ¬ ∀ i < 4, NontrivPalindrome (b+i) n

open Finset
open OMA.S_mo_268590 OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3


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

private lemma leftMove {Q k a s v : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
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

private lemma rightMove {Q k c t u : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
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

private lemma conflict {B k a s t v u : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<B)
    (ha : 2*k*a ≤ B+k) (hs : 2*s ≤ B+3*k+2) (ht : B+1 ≤ 2*t+k+2)
    (hv : s+2*k-(B-2*k*a)-1 ≤ v)
    (hu : t+(B+1)-2*k*(a-1)-1 ≤ u)
    (d1 : oddWeight (B-1) k (a+1) (a-1) v t ≤ 4*s+2*(k-2)*(B-1))
    (d2 : 4*t ≤ oddWeight B k a (a-2) s u) : False := by
  have h : 10*k+20 < B := by nlinarith
  unfold oddWeight at d1 d2
  linarith only [h,hk,ha,hs,ht,d1,d2,mul_le_mul_of_nonneg_left hv (show 0 ≤ B-1 by omega),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ B+2 by omega)]

private lemma moveBoth {Q W k n : ℕ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<Q)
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
  have big : 6*(k:ℤ)*(k+1)<Q := by exact_mod_cast hb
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
    apply rightMove (by omega : 4 ≤ (k:ℤ)) (show 6*(k:ℤ)*(k+1)<Q+1 by omega)
      (by linarith) hca (by unfold t; exact_mod_cast ht) (by unfold t; positivity)
    have e := fall2 (↑(Q+1:ℕ)) (by omega) (2*k-1)
    rw [show ((Q+1:ℕ):ℤ)+1 = ((Q+2:ℕ):ℤ) by omega] at e
    have f := compareFloors (n:=n) (by omega) (by omega) _ _ (by positivity) e
    rw [top (Q+1) (by omega) (by omega),top (Q+2) (by omega) le_rfl] at f
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,hp,hAC,hCZ] at f
    unfold t u
    linarith only [f]

theorem OMA.solution : OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3.H1 := by
  intro n b k hb hk B a c s t big lo hi hA hac hcz ha ha' hc hc' hs hs' ht ht' all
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
    have hpal := (all (D-b) (by unfold B at u; omega)).2
    rw [Nat.add_sub_of_le h] at hpal
    have mid : n/D^(2*k) = n%D := middle (by omega) hn hlen hpal
    have hh := prefix_two (p:=2*k-1) (by omega : 2 ≤ D) hn (by omega) hpal
    rwa [show 2*k-1+1=2*k by omega,mid] at hh
  obtain ⟨hv,hu⟩ := moveBoth hk big rfl top hA hac hcz ha ha' hc' hs ht'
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
  have d1 := (combine hk bp hn (lengths B (by omega) (by omega))
    (all 1 (by decide)).2 hA' hc0).2
  have d2 := (combine (b:=B) hk (by omega) hn (lengths (B+1) (by omega) (by omega))
    (all 2 (by decide)).2 ha0 hz0).1
  have hca : ((n%(B+1):ℕ):ℤ) = (a:ℤ)-1 := by change a=n%(B+1)+1 at hac; omega
  have hza : ((n%(B+2):ℕ):ℤ) = (a:ℤ)-2 := by change c=n%(B+2)+1 at hcz; omega
  apply conflict (B:=B) (a:=a) (k:=k) (by omega) (by exact_mod_cast big)
    (by exact_mod_cast ha) (by exact_mod_cast hs') (by exact_mod_cast ht) hv hu
  · rw [show (B:ℤ)-1=b by omega,← show ((n%b:ℕ):ℤ)=(a:ℤ)+1 by exact_mod_cast hA,← hca]
    exact d1
  · rw [← hza]
    exact d2
