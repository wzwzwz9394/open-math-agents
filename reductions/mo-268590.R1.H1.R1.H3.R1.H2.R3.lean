import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1
import Mathlib

/-!
# Four consecutive bases: determine all three drops in the leading digits
-- Source: https://mathoverflow.net/questions/268590
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382059
-- Credit: @parton69 and @davidNbreslauer for the shared-index setting.
-- Credit: @wtho704, @PanoramicaSystems and @Dugongue for earlier reductions and statement.

Adapt the interior estimates of #382059 to k ≥ 4 without primality.
Then transfer both interior prefixes outwards. The only possible profiles
have successive drops 1,1,1 or 3,1,2. The latter requires even initial base.
For an earlier treatment of the possible indices see PR #221553.
-- Credit: @kumagi
-- Source: https://oeis.org/A333512

For a palindrome polynomial P of degree 2k, reciprocity at x = ±1 gives
(1 - k x B) P(B+x) ≡ P(x) modulo B². We prove this along with bounds
for the ordinary and alternating digit sums by removing the outer digits.
-/
namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3
open OMA.S_mo_268590

lemma even_power (B x : ℤ) (hx : x^2=1) (k : ℕ) :
    ∃ t : ℤ, (B+x)^(2*k) = 1 + 2*k*x*B + B^2*t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*(B+x)^2 + 1 + 4*k + 2*k*x*B, ?_⟩
    rw [Nat.mul_succ, pow_add, ht]
    push_cast
    linear_combination (1+2*(k:ℤ)*x*B+4*k*B^2)*hx

lemma peel {l : List ℕ} {k : ℕ} (hl : l.length=2*(k+1)+1)
    (hp : l.reverse=l) :
    ∃ a m, l=a::(m++[a]) ∧ m.length=2*k+1 ∧ m.reverse=m := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h; simp [h] at hl)
  rcases List.eq_nil_or_concat r with h|⟨m,b,h⟩
  · simp [h] at hl
  rw [List.concat_eq_append] at h
  subst r
  simp only [List.reverse_cons,List.reverse_append] at hp
  obtain ⟨rfl,e⟩ := List.cons.inj hp
  refine ⟨_,m,rfl,?_,List.append_cancel_right e⟩
  simp at hl
  omega

lemma symmetric_eval {B x M : ℤ} {b k : ℕ} (hx : x=1 ∨ x= -1) (hb : (b:ℤ)=B+x)
    (l : List ℕ) (hl : l.length=2*k+1) (hp : l.reverse=l)
    (bound : ∀ a ∈ l, (a:ℤ) ≤ M) :
    ∃ s t : ℤ, (1-k*x*B)*((Nat.ofDigits b l : ℕ):ℤ)=s+B^2*t ∧
      (x=1 → 0 ≤ s ∧ s ≤ (2*k+1)*M) ∧
      (x= -1 → -(k:ℤ)*M ≤ s ∧ s ≤ (k+1)*M) := by
  have xx : x^2=1 := by rcases hx with h|h <;> rw [h] <;> decide
  induction k generalizing l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    have ha := bound a (by simp)
    refine ⟨a,0,by rw [Nat.ofDigits_singleton]; simp,?_,?_⟩ <;> simp <;> omega
  | succ k ih =>
    obtain ⟨a,m,rfl,hm,pm⟩ := peel hl hp
    obtain ⟨s,t,e,h1,h2⟩ := ih m hm pm (fun v hv => bound v (by simp [hv]))
    have ha := bound a (by simp)
    obtain ⟨z,hz⟩ := even_power B x xx (k+1)
    let K : ℤ := k+1
    have coeff : (1-K*x*B)*(B+x) = x*(1-k*x*B)-K*x*B^2 := by
      unfold K
      linear_combination -B*xx
    have ends : (1-K*x*B)*(1+(B+x)^(2*(k+1))) =
        2+B^2*((1-K*x*B)*z-2*K^2) := by
      rw [hz]
      push_cast
      unfold K
      linear_combination -2*((k:ℤ)+1)^2*B^2*xx
    refine ⟨2*a+x*s, (a:ℤ)*((1-K*x*B)*z-2*K^2)+x*t-K*x*Nat.ofDigits b m,?_,?_,?_⟩
    · have form : ((Nat.ofDigits b (a::(m++[a])) : ℕ):ℤ) =
          a*(1+(B+x)^(2*(k+1)))+(B+x)*Nat.ofDigits b m := by
        rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,hm]
        push_cast
        rw [hb,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
        ring
      rw [form, Nat.cast_succ]
      change (1-K*x*B)*_ = _
      linear_combination (a:ℤ)*ends + ((Nat.ofDigits b m : ℕ):ℤ)*coeff + x*e
    · intro h
      specialize h1 h
      rw [h,Nat.cast_succ]
      constructor <;> linarith
    · intro h
      specialize h2 h
      rw [h,Nat.cast_succ]
      constructor <;> linarith

lemma middle {B n p : ℕ} (hB : 2 ≤ B) (hn : 0 < n)
    (len : (Nat.digits B n).length=p+1)
    (pal : (Nat.digits B n).reverse=Nat.digits B n) :
    n/B^p = n%B := by
  have e : (Nat.digits B n).drop p = [n%B] := by
    rw [← pal, List.drop_reverse,len,Nat.add_sub_cancel_left,
      Nat.digits_eq_cons_digits_div (by omega) (by omega)]
    simp
  rw [Nat.self_div_pow_eq_ofDigits_drop p n hB,e,Nat.ofDigits_singleton]

lemma neighbor {b B n k : ℕ} {x M : ℤ} (hb : 1 < b) (hx : x=1 ∨ x= -1)
    (h : (b:ℤ)=B+x) (hbM : (b:ℤ) ≤ M+1)
    (len : (Nat.digits b n).length=2*k+1)
    (pal : (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ s t : ℤ, (1-k*x*B)*n=s+(B:ℤ)^2*t ∧
      (x=1 → 0 ≤ s ∧ s ≤ (2*k+1)*M) ∧
      (x= -1 → -(k:ℤ)*M ≤ s ∧ s ≤ (k+1)*M) := by
  have h := symmetric_eval (M:=M) hx h _ len pal (by
    intro a ha
    have := Nat.digits_lt_base hb ha
    omega)
  rw [Nat.ofDigits_digits] at h
  exact h

lemma window {B n k : ℕ} (hB : 3 ≤ B) (hk : 4 ≤ k) (hn : 0 < n)
    (len : ∀ b : ℕ, B-1 ≤ b → b ≤ B+1 → (Nat.digits b n).length=2*k+1)
    (pal : ∀ b : ℕ, B-1 ≤ b → b ≤ B+1 →
      (Nat.digits b n).reverse=Nat.digits b n) :
    ∃ m : ℤ, 2*(k:ℤ)*(n/B^(2*k):ℕ)-k ≤ m*B ∧
      m*B ≤ 2*(k:ℤ)*(n/B^(2*k):ℕ)+3*k ∧
      ∃ r : ℤ, -(k:ℤ)-2 ≤ 2*((n/B%B:ℕ):ℤ)-(m+2*r)*B ∧
        2*((n/B%B:ℕ):ℤ)-(m+2*r)*B ≤ 3*k+2 := by
  obtain ⟨s,t,ep,hp,_⟩ := neighbor (B:=B) (x:=1) (M:=B) (by omega) (by simp)
    (by omega) (by omega) (len (B+1) (by omega) le_rfl) (pal _ (by omega) le_rfl)
  obtain ⟨v,w,em,_,hm⟩ := neighbor (B:=B) (x:= -1) (M:=(B:ℤ)-1) (by omega) (by simp)
    (by omega) (by omega) (len (B-1) le_rfl (by omega)) (pal _ le_rfl (by omega))
  obtain ⟨hs,hs'⟩ := hp rfl
  obtain ⟨hv,hv'⟩ := hm rfl
  let m := w-t-2*(k:ℤ)*(n/B:ℕ)
  have eb : (n%B:ℕ)+(B:ℤ)*(n/B:ℕ)=(n:ℤ) := by exact_mod_cast Nat.mod_add_div n B
  have eq : (m*B-2*(k:ℤ)*(n%B:ℕ))*B=s-v := by
    unfold m
    linear_combination ep - em - 2*(k:ℤ)*B*eb
  have bp : (0:ℤ)<B := by omega
  have lb : -(k:ℤ)-1 < m*B-2*(k:ℤ)*(n%B:ℕ) := by
    apply (Int.mul_lt_mul_right bp).mp
    linarith
  have ub : m*B-2*(k:ℤ)*(n%B:ℕ) < 3*k+1 := by
    apply (Int.mul_lt_mul_right bp).mp
    linarith
  rw [middle (by omega) hn (len B (by omega) (by omega)) (pal B (by omega) (by omega))]
  let r := t+(k:ℤ)*(n/B:ℕ)-(n/B/B:ℕ)
  have eb' : (n/B%B:ℕ)+(B:ℤ)*(n/B/B:ℕ)=((n/B:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/B) B
  have sum : (2*((n/B%B:ℕ):ℤ)-(m+2*r)*B)*B=s+v-2*(n%B:ℕ) := by
    unfold r m
    linear_combination ep + em + 2*eb + 2*(B:ℤ)*eb'
  have ha : ((n%B:ℕ):ℤ)<B := by exact_mod_cast Nat.mod_lt _ (by omega : 0<B)
  refine ⟨m,by omega,by omega,r,?_,?_⟩
  · apply (Int.mul_le_mul_right bp).mp
    linarith
  · apply (Int.mul_le_mul_right bp).mp
    linarith

lemma spread (B p : ℕ) : B*(B+1)^p ≤ B*B^p + p*(B+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := Nat.pow_le_pow_left (Nat.le_succ B) p
    have h := Nat.mul_le_mul_right (B+1) ih
    rw [pow_succ,pow_succ]
    linarith only [h,Nat.mul_le_mul_left (B+1) e,Nat.zero_le (B^p)]

lemma rise (B p : ℕ) : (B+p)*B^p ≤ B*(B+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_right (B+1) ih
    rw [pow_succ,pow_succ]
    linarith only [h,Nat.zero_le (p*B^p)]

lemma leading_bounds {B p n : ℕ} (hb : 2 ≤ B) (hn : n < B^(p+1))
    (hl : (B+1)^p ≤ n) :
    let a := n/B^p
    let c := n/(B+1)^p
    1 ≤ c ∧ c ≤ a ∧ a < B ∧ a ≤ c+p ∧ p*c < B*(a+1-c) := by
  intro a c
  have ab : a < B := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < B^p)).mpr
    rwa [mul_comm, ← pow_succ]
  have ca : c ≤ a := Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) p) (by positivity)
  have hc : c*(B+1)^p ≤ n := Nat.div_mul_le_self _ _
  have ha : a*B^p ≤ n := Nat.div_mul_le_self _ _
  have uc : n < (c+1)*(B+1)^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have ua : n < (a+1)*B^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa),ca,ab,?_,?_⟩
  · have t : a*(B+1)^p ≤ a*B^p + p*(B+1)^p := by
      have e := Nat.mul_le_mul_left (B-a) (Nat.pow_le_pow_left (show B ≤ B+1 by omega) p)
      rw [Nat.sub_mul,Nat.sub_mul] at e
      have l := Nat.mul_le_mul_right (B^p) ab.le
      have r := Nat.mul_le_mul_right ((B+1)^p) ab.le
      have := spread B p
      omega
    have h : a < (c+p+1) := Nat.lt_of_mul_lt_mul_right
      (show a*(B+1)^p < (c+p+1)*(B+1)^p by linarith only [ha,uc,t])
    omega
  · have t := Nat.mul_le_mul_left c (rise B p)
    have h : p*c+B*c < B*(a+1) := Nat.lt_of_mul_lt_mul_right
      (show (p*c+B*c)*B^p < B*(a+1)*B^p by
        linarith only [t,Nat.mul_le_mul_left B hc,Nat.mul_lt_mul_of_pos_left ua (by omega : 0<B)])
    rw [Nat.mul_sub]
    omega

lemma compare_indices {B k a c m j : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (hc : 1 ≤ c) (ca : c ≤ a) (ab : a < B) (ac : a ≤ c+2*k)
    (pc : 2*k*c < B*(a+1-c))
    (ma : 2*k*a-k ≤ m*B) (mb : m*B ≤ 2*k*a+3*k)
    (ja : 2*k*c-k ≤ j*(B+1)) (jb : j*(B+1) ≤ 2*k*c+3*k) :
    m=j ∧ a ≤ c+1 ∧ (m=1 ∨ m=2) := by
  have pos : 0 < B := by nlinarith
  have large : 3*k < B := by nlinarith
  have jp : 1 ≤ j := by
    by_contra! h
    have t : j ≤ 0 := by omega
    nlinarith
  have jmax : j ≤ 2*k := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_right (show 2*k+1 ≤ j by omega) (by omega : 0 ≤ B+1)
    nlinarith
  have eq : m=j := by
    rcases lt_trichotomy m j with h|h|h
    · have t := mul_le_mul_of_nonneg_right (show m+1 ≤ j by omega) pos.le
      nlinarith
    · exact h
    · have t := mul_le_mul_of_nonneg_right (show j+1 ≤ m by omega) pos.le
      nlinarith
  subst j
  have gap : a ≤ c+1 := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_left (show c+2 ≤ a by omega) (by omega : 0 ≤ k)
    linarith
  refine ⟨rfl,gap,?_⟩
  have lim := mul_le_mul_of_nonneg_left (show a+1-c ≤ 2 by omega) pos.le
  have endpt : m < 3 := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_right h (by omega : 0 ≤ B+1)
    linarith
  omega

lemma parity_strip {k B c r m : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (lo : 0 ≤ c) (hi : c < B)
    (h : -k-2 ≤ 2*c-(m+2*r)*B ∧ 2*c-(m+2*r)*B ≤ 3*k+2) :
    (m=1 → B-k-2 ≤ 2*c ∧ 2*c ≤ B+3*k+2) ∧
    (m=2 → 2*c ≤ 3*k+2 ∨ 2*B-k-2 ≤ 2*c) := by
  have big : 3*k+2 < B := by nlinarith
  have low : 0 ≤ m+2*r := by
    by_contra! e
    have t := mul_le_mul_of_nonneg_right (show m+2*r ≤ -1 by omega) (by omega : 0 ≤ B)
    linarith
  have high : m+2*r ≤ 2 := by
    by_contra! e
    have t := mul_le_mul_of_nonneg_right (show 3 ≤ m+2*r by omega) (by omega : 0 ≤ B)
    linarith
  rcases (show m+2*r=0 ∨ m+2*r=1 ∨ m+2*r=2 by omega) with e|e|e <;>
    rw [e] at h <;> omega

lemma prefix_two {B n p : ℕ} (hb : 2 ≤ B) (hn : 0 < n)
    (len : (Nat.digits B n).length=p+1+1)
    (pal : (Nat.digits B n).reverse=Nat.digits B n) :
    n/B^p = n/B%B + B*(n/B^(p+1)) := by
  have nz : n/B ≠ 0 := by
    have l := (Nat.lt_digits_length_iff (by omega : 1<B) n).mp (by omega : 1 < (Nat.digits B n).length)
    rw [pow_one] at l
    exact Nat.ne_of_gt (Nat.div_pos l (by omega))
  have e : (Nat.digits B n).drop p = [n/B%B,n%B] := by
    rw [← pal, List.drop_reverse,len,show p+1+1-p=2 by omega,
      Nat.digits_eq_cons_digits_div (by omega) (by omega),Nat.digits_eq_cons_digits_div (by omega) nz]
    simp
  rw [middle hb hn len pal,Nat.self_div_pow_eq_ofDigits_drop p n hb,e,
    Nat.ofDigits_cons,Nat.ofDigits_singleton]

lemma change_base {B n p a c s t : ℕ} (hb : 2 ≤ B)
    (left : n/B^p=s+B*a) (right : n/(B+1)^p=t+(B+1)*c) :
    (p+1)*c+t+B*c ≤ B*a+s := by
  have lo := Nat.div_mul_le_self n ((B+1)^p)
  rw [right] at lo
  have hi : n < (s+B*a+1)*B^p :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [left]; omega)
  have e := Nat.mul_le_mul_left (t+(B+1)*c) (rise B p)
  have lt : (t+(B+1)*c)*(B+p) < (s+B*a+1)*B := Nat.lt_of_mul_lt_mul_right
    (show (t+(B+1)*c)*(B+p)*B^p < (s+B*a+1)*B*B^p by
      linarith only [e,Nat.mul_lt_mul_of_pos_left (lo.trans_lt hi) (by omega : 0<B)])
  have l : (p+1)*c+t+B*c < B*a+s+1 := Nat.lt_of_mul_lt_mul_right
    (show ((p+1)*c+t+B*c)*B < (B*a+s+1)*B by
      linarith only [lt,Nat.zero_le (t*p),Nat.zero_le (c*p)])
  omega

lemma sharpen {k B a c s t m : ℤ} (hk : 4 ≤ k) (hb : 4*k^2+6*k < B)
    (ca : c ≤ a) (ac : a ≤ c+1) (hs : s < B) (ht : 0 ≤ t)
    (bound : m*(B+1) ≤ 2*k*c+3*k) (shift : 2*k*c+t+B*c ≤ B*a+s)
    (cen : m=1 → B-k-2 ≤ 2*s ∧ 2*s ≤ B+3*k+2)
    (ends : m=2 → 2*s ≤ 3*k+2 ∨ 2*B-k-2 ≤ 2*s)
    (right : m=2 → 2*t ≤ 3*k+2 ∨ 2*(B+1)-k-2 ≤ 2*t)
    (hm : m=1 ∨ m=2) :
    a=c+1 ∧ (m=2 → 2*B-k-2 ≤ 2*s ∧ 2*t ≤ 3*k+2) := by
  have big : 10*k < B := by nlinarith
  have gap : a=c+1 := by
    by_contra! h
    have z : a=c := by omega
    rw [z] at shift
    rcases hm with q|q
    · specialize cen q
      rw [q] at bound
      linarith
    · rw [q] at bound
      linarith
  refine ⟨gap,fun h => ?_⟩
  rw [h] at bound
  rw [gap] at shift
  rcases ends h with e|e <;> rcases right h with f|f <;> constructor <;> linarith

lemma transfer {q n h : ℕ} (hq : 2 ≤ q) :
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

lemma exterior {q n h : ℕ} (hq : 2 ≤ q)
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

lemma profile {k B x a c z s t m : ℤ} (hk : 4 ≤ k) (hb : 6*k*(k+1)<B)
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

lemma even_start {n B : ℕ} (hh : B ∣ n-n%B) (hr : (B+2) ∣ n-n%(B+2))
    (e : n%B=n%(B+2)+3) : Even (B-1) := by
  have left := Nat.mod_le n B
  have right := Nat.mod_le n (B+2)
  by_cases he : Even B
  · have h2 := even_iff_two_dvd.mp he
    have h4 := dvd_trans h2 hh
    have h5 := dvd_trans (show 2 ∣ B+2 by omega) hr
    omega
  · rw [even_iff_two_dvd] at *
    omega

lemma outside {B n k : ℕ} (hb : 3 ≤ B) (hk : 4 ≤ k)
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

def H1 : Prop :=
  ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →
    n%b=a+1 → a=c+1 → c=n%(b+3)+1 →
    2*k*a ≤ 1*B+k → 1*B ≤ 2*k*a+3*k →
    2*k*c ≤ 1*(B+1)+k → 1*(B+1) ≤ 2*k*c+3*k →
    B ≤ 2*s+k+2 → 2*s ≤ B+3*k+2 →
    B+1 ≤ 2*t+k+2 → 2*t ≤ B+1+3*k+2 →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) n

def H2 : Prop :=
  ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →
    Even b → n%b=a+3 → a=c+1 → c=n%(b+3)+2 →
    2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →
    2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →
    2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) n
set_option maxHeartbeats 1800000 in
lemma classify (one : H1) (twoCases : H2) {n b k : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k)
    (large : 6*k*(k+1)<b+1) (lo : (b+3)^(2*k) ≤ n) (hi : n < b^(2*k+1))
    (all : ∀ i < 4, NontrivPalindrome (b+i) n) : False := by
  let B := b+1
  change 6*k*(k+1)<B at large
  have hB : 3 ≤ B := by unfold B; omega
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have pal := fun i (h : i<4) => (all i h).2
  have base : B-1=b := by unfold B; omega
  have lo' : (B+2)^(2*k) ≤ n := lo
  have hi' : n < (B-1)^(2*k+1) := by rwa [base]
  have lengths (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo')
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi'.trans_le (Nat.pow_le_pow_left h _))
    omega
  have symm (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) :
      (Nat.digits D n).reverse=Nat.digits D n := by
    simpa only [show b+(D-b)=D by omega] using pal (D-b) (by omega)
  have win := fun (D : ℕ) (h : B ≤ D) (u : D ≤ B+1) =>
    window (B:=D) (by omega) hk (by omega : 0<n)
      (fun v hv hv' => lengths v (by omega) (by omega))
      (fun v hv hv' => symm v (by omega) (by omega))
  have leading (D : ℕ) (h : B-1 ≤ D) (u : D ≤ B+2) : n/D^(2*k)=n%D :=
    middle (by omega) (by omega) (lengths D (by omega) (by omega)) (symm D (by omega) (by omega))
  have short : ¬ B ≤ 4*k^2+6*k := by nlinarith
  obtain ⟨m,m1,m2,r,sr⟩ := win B le_rfl (by omega)
  obtain ⟨j,j1,j2,q,tq⟩ := win (B+1) (by omega) le_rfl
  have bounds := leading_bounds (B:=B) (p:=2*k) (by omega)
    (hi'.trans_le (Nat.pow_le_pow_left (by omega) _))
    ((Nat.pow_le_pow_left (by omega) _).trans lo')
  dsimp only at bounds
  obtain ⟨hc,ca,ab,ac,pc⟩ := bounds
  rw [leading B (by omega) (by omega)] at m1 m2 ca ab ac pc
  rw [leading (B+1) (by omega) (by omega)] at j1 j2 hc ca ac pc
  have bk : 4*(k:ℤ)^2+6*k < B := by exact_mod_cast Nat.lt_of_not_ge short
  have ki : (4:ℤ) ≤ k := by omega
  have pc' : 2*(k:ℤ)*(n%(B+1):ℕ) < (B:ℤ)*((n%B:ℕ)+1-((n%(B+1):ℕ):ℤ)) := by
    rw [Nat.mul_sub] at pc
    have e : 2*k*(n%(B+1))+B*(n%(B+1)) < B*(n%B+1) := by omega
    rw [mul_sub]
    apply lt_sub_iff_add_lt.mpr
    exact_mod_cast e
  simp only [Nat.cast_add,Nat.cast_one] at j1 j2 tq
  obtain ⟨eq,gap,hm⟩ := compare_indices ki bk (by exact_mod_cast hc)
    (by exact_mod_cast ca) (by exact_mod_cast ab) (by exact_mod_cast ac) pc' m1 m2 j1 j2
  subst j
  have sh := parity_strip ki bk (by positivity) (by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B)) sr
  have th := parity_strip ki (B:=(B:ℤ)+1) (c:=((n/(B+1)%(B+1):ℕ):ℤ)) (by omega) (by positivity)
    (by exact_mod_cast Nat.mod_lt (n/(B+1)) (by omega : 0<B+1)) tq
  have two (D : ℕ) (h : B ≤ D) (u : D ≤ B+1) :
      n/D^(2*k-1) = n/D%D + D*(n%D) := by
    have e := prefix_two (p:=2*k-1) (B:=D) (n:=n) (by omega) (by omega)
      (by rw [show 2*k-1+1=2*k by omega]; exact lengths D (by omega) (by omega))
      (symm D (by omega) (by omega))
    rwa [show 2*k-1+1=2*k by omega,leading D (by omega) (by omega)] at e
  have shift := change_base (by omega) (two B le_rfl (by omega)) (two (B+1) (by omega) le_rfl)
  rw [show 2*k-1+1=2*k by omega] at shift
  obtain ⟨drop,ends⟩ := sharpen ki bk (t:=((n/(B+1)%(B+1):ℕ):ℤ)) (by exact_mod_cast ca) gap
    (by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B)) (by positivity)
    j2 (by exact_mod_cast shift) sh.1 sh.2 th.2 hm
  obtain ⟨l,u,v,w⟩ := outside hB hk leading two
  have sl : m*B-k-2 ≤ 2*((n/B%B:ℕ):ℤ) := by
    rcases hm with h|h
    · rw [h,one_mul]; exact (sh.1 h).1
    · rw [h]; exact (ends h).1
  have su : 2*((n/B%B:ℕ):ℤ) ≤ B+3*k+2 ∨ ((n/B%B:ℕ):ℤ)<B ∧ m=2 := by
    rcases hm with h|h
    · exact Or.inl (sh.1 h).2
    · exact Or.inr ⟨by exact_mod_cast Nat.mod_lt (n/B) (by omega : 0<B),h⟩
  have tu : 2*((n/(B+1)%(B+1):ℕ):ℤ) ≤ (2-m)*(B+1)+3*k+2 := by
    rcases hm with h|h
    · rw [h,show (2:ℤ)-1=1 by decide,one_mul]; exact (th.1 h).2
    · rw [h,sub_self,zero_mul,zero_add]; exact (ends h).2
  have big : 6*(k:ℤ)*(k+1)<B := by exact_mod_cast large
  obtain ⟨left,right⟩ := profile ki big (by exact_mod_cast ab) drop hm m1 j2 sl su
    (by positivity) tu l u v w
  rw [base] at left
  rw [show B+2=b+3 by rfl] at right
  rcases hm with h|h
  · obtain ⟨x,y⟩ := sh.1 h
    obtain ⟨z,f⟩ := th.1 h
    rw [h,one_mul] at m1 m2 j1 j2
    rw [sub_le_iff_le_add] at m1 j1
    norm_cast at m1 m2 j1 j2
    rw [h] at left right
    unfold B at *
    apply one n b k hb hk large lo hi _ _ _ _ _ _ _ _ _ _ _ all <;> omega
  · obtain ⟨x,y⟩ := ends h
    rw [h] at m1 m2 j1 j2 left right
    rw [sub_le_iff_le_add] at m1 j1
    norm_cast at m1 m2 j1 j2
    have div (D : ℕ) : D ∣ n-n%D := by
      have h := Nat.mod_add_div n D
      exact ⟨n/D,by omega⟩
    have even := even_start (div B) (div (B+2)) (by rw [show B+2=b+3 by rfl]; omega)
    rw [base] at even
    unfold B at *
    apply twoCases n b k hb hk large lo hi even _ _ _ _ _ _ _ _ _ all <;> omega

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1.H2 := by
  intro one two k hk b j e E t T z hb
  dsimp only
  intro large _ _ _ _ _ _ _ lo hi _ _ pal
  exact classify one two hb hk large lo hi pal

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3
