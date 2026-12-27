import OMAReductions.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a333512.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a333512.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H3 := ∀ n B k : ℕ, n.Prime → 11 ≤ B → 5 ≤ k →     (B+2)^(2*k) ≤ n → n < (B-1)^(2*k+1) → 4*k^2+6*k < B →     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     a=c+1 →     2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →     2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →     2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →     ¬ ∀ i < 4, (Nat.digits (B-1+i) n).reverse = Nat.digits (B-1+i) n

open Finset
open OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1


-- Use the exterior transfer and profile of @kumagi (#382100) as in my #382775.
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


-- Strengthen my MO 268590 estimate (#382567) by keeping the exact cubic correction.
private lemma powerBound (q : ℤ) (hq : 1 ≤ q) (p : ℕ) :
    (6*q^3 - 6*(p:ℤ)*q^2 + (p:ℤ)*(p-1)*(3*q-p+2))*q^p ≤
    6*q^3*(q-1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ q p,pow_succ (q-1) p]
    push_cast
    have hpn : 0 ≤ (p:ℤ)*(p-1)*(p-2) := by
      rcases p with _|(_|p)
      · simp
      · norm_num
      · push_cast
        exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h1 := mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ q-1)
    have h2 := mul_nonneg hpn (pow_nonneg (by omega : 0 ≤ q) p)
    linarith only [h1,h2]

private lemma boundCoeff (q k c z E : ℤ) (hk : 4 ≤ k)
    (hb : 4*k^2+6*k < q-2) (hE : 1 ≤ E) (he : k*c = q-E-k-2) (hz : c=z+2) :
    6*q^2*(z*q+E+4*k+3) ≤ c*(6*q^3-6*(2*k)*q^2+(2*k)*(2*k-1)*(3*q-2*k+2)) := by
  have hq : 0 < q := by nlinarith
  have h1 : (2*k-1)*(3*E+5*k+4) ≤ 3*q*E := by
    have h : 3*E+5*k+4 ≤ (5*k+7)*E := by nlinarith
    have h' : (2*k-1)*(5*k+7) ≤ 3*q := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (by omega : 0 ≤ 2*k-1),
      mul_le_mul_of_nonneg_right h' (by omega : 0 ≤ E)]
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  have h3 : 0 ≤ (2*k-1)*(E+k+2)*(2*k-2) := by
    have : 0 ≤ 2*k-1 := by omega
    exact mul_nonneg (mul_nonneg this (by omega)) (by omega)
  have h4 : z = c - 2 := by omega
  rw [h4]
  have ident :
      c*(6*q^3-6*(2*k)*q^2+(2*k)*(2*k-1)*(3*q-2*k+2))-6*q^2*((c-2)*q+E+4*k+3)
      = 2*(3*E*q^2-(2*k-1)*(3*E+5*k+4)*q+(2*k-1)*(E+k+2)*(2*k-2)) := by
    linear_combination (-12*q^2+2*(2*k-1)*(3*q-2*k+2))*he
  linarith only [ident,h2,h3]

private lemma trailingPair (n q : ℕ) :
    ∃ w : ℤ, (n:ℤ) = ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q%q:ℕ):ℤ) + (q:ℤ)^2*w := by
  refine ⟨((n/q/q:ℕ):ℤ), ?_⟩
  have a : ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q:ℕ):ℤ) = n := by exact_mod_cast Nat.mod_add_div n q
  have b : ((n/q%q:ℕ):ℤ) + (q:ℤ)*((n/q/q:ℕ):ℤ) = ((n/q:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/q) q
  linear_combination -a - (q:ℤ)*b

private lemma leftBound {B n k : ℕ} (hk : 4 ≤ k) (hB : 4*k^2+6*k<B)
    (ha : 2*k*(n%B) ≤ 2*B+k) (hs : 2*B ≤ 2*(n/B%B)+k+2)
    (len : (Nat.digits (B+1) n).length=2*k+1)
    (pal : (Nat.digits (B+1) n).reverse=Nat.digits (B+1) n) :
    k*(n%B) < B := by
  have big : 4*k+5 < B := by nlinarith
  obtain ⟨u,v,eq,hp,_⟩ := neighbor (B:=B) (x:=1) (M:=B) (by omega) (by simp)
    (by push_cast; ring) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n B
  let a : ℤ := ((n%B:ℕ):ℤ)
  let s : ℤ := ((n/B%B:ℕ):ℤ)
  let j := w-(k:ℤ)*s-(k:ℤ)*B*w-v
  have id : u = a + (B:ℤ)*(s-k*a+B*j) := by
    unfold j s a
    linear_combination -eq + (1-(k:ℤ)*B)*ew
  have hm : 0 ≤ a ∧ a < B := ⟨by unfold a; positivity, by unfold a; exact_mod_cast Nat.mod_lt n (by omega : 0 < B)⟩
  have hx : s < B := by unfold s; exact_mod_cast Nat.mod_lt (n/B) (by omega : 0 < B)
  have hbx : 2*(k:ℤ)*a ≤ 2*B+k := by unfold a; exact_mod_cast ha
  have hsx : 2*(B:ℤ) ≤ 2*s+k+2 := by unfold s; exact_mod_cast hs
  have e : (k:ℤ)*a < B := by
    by_contra! h
    rw [mul_assoc] at hbx
    by_cases hj : 1 ≤ j
    · have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ (B:ℤ) by positivity)
      have g : 2*(k:ℤ)+2 ≤ s-k*a+B*j := by omega
      linarith only [hp.2,id,hm.1,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity),show 0 < (B:ℤ) by omega]
    · have hmul := mul_le_mul_of_nonneg_left (by omega : j ≤ 0) (show 0 ≤ (B:ℤ) by positivity)
      have g : s-k*a+B*j ≤ -1 := by omega
      linarith only [hp.1,id,hm.2,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity)]
  unfold a at e
  exact_mod_cast e

private lemma rightBound {q n k : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (E : ℤ) (he : 1 ≤ E)
    (hz : (k:ℤ)*((n%q:ℕ):ℤ) = (q:ℤ)-E-3*k-2)
    (len : (Nat.digits (q-1) n).length=2*k+1)
    (pal : (Nat.digits (q-1) n).reverse=Nat.digits (q-1) n) :
    ((n/q%q:ℕ):ℤ) ≤ E+4*k+2 := by
  obtain ⟨u,v,eq,_,hp⟩ := neighbor (B:=q) (x:= -1) (M:=(q:ℤ)-2) (by omega) (by simp)
    (by omega) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n q
  let z : ℤ := ((n%q:ℕ):ℤ)
  let U : ℤ := ((n/q%q:ℕ):ℤ)
  let j := w+(k:ℤ)*U+(k:ℤ)*q*w-v
  have id : u = z + (q:ℤ)*(U+k*z+q*j) := by
    unfold j U z
    linear_combination -eq + (1+(k:ℤ)*q)*ew
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz' : z < q := by unfold z; exact_mod_cast Nat.mod_lt n (by omega : 0 < q)
  have hu : U < q := by unfold U; exact_mod_cast Nat.mod_lt (n/q) (by omega : 0 < q)
  have hq0 : 0 ≤ (q:ℤ) := by positivity
  change (k:ℤ)*z = _ at hz
  change U ≤ _
  by_cases hj : j ≤ -2
  · have hmul := mul_le_mul_of_nonneg_left hj hq0
    have g : U+k*z+q*j ≤ -(k:ℤ)-1 := by omega
    linarith only [hp.1,id,hz',mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]
  · have hmul := mul_le_mul_of_nonneg_left (by omega : (-1:ℤ) ≤ j) hq0
    by_contra! h
    have g : (k:ℤ)+1 ≤ U+k*z+q*j := by omega
    linarith only [hp.2,id,hz0,mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]

private lemma impossible {q n k c z : ℕ} (hk : 4 ≤ k)
    (hlarge : 4*k^2+6*k+2 < q)
    (lo : c*(q-1)^(2*k) ≤ n)
    (top : n/q^(2*k-1) = n/q%q + q*z)
    (E : ℤ) (he : 1 ≤ E)
    (hc : (k:ℤ)*c = (q:ℤ)-E-k-2)
    (hz : c=z+2)
    (hU : ((n/q%q:ℕ):ℤ) ≤ E+4*k+2) : False := by
  have qpos : 0 < q := by omega
  have hq : (1:ℤ) ≤ q := by omega
  have b := boundCoeff q k c z E (by omega) (by
    have e : 4*(k:ℤ)^2+6*k+2 < q := by exact_mod_cast hlarge
    omega) he hc (by exact_mod_cast hz)
  have v := powerBound q hq (2*k)
  push_cast at v
  have l : (c:ℤ)*((q:ℤ)-1)^(2*k) ≤ n := by
    rw [show (q:ℤ)-1 = ((q-1:ℕ):ℤ) by omega]
    exact_mod_cast lo
  have u : n*q < (n/q%q+q*z+1)*q^(2*k) := by
    have e : n < (n/q%q+q*z+1)*q^(2*k-1) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < q^(2*k-1))).mp (by omega)
    have f := Nat.mul_lt_mul_of_pos_right e qpos
    rw [mul_assoc, ← pow_succ, show 2*k-1+1 = 2*k by omega] at f
    exact f
  have h : (n:ℤ)*q < ((z:ℤ)*q+E+4*k+3)*(q:ℤ)^(2*k) := by
    have u' : (n:ℤ)*q < (((n/q%q:ℕ):ℤ)+(q:ℤ)*z+1)*(q:ℤ)^(2*k) := by exact_mod_cast u
    exact u'.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (q:ℤ)^(2*k)),
    mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (c:ℤ)),
    mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 6*(q:ℤ)^3),
    mul_lt_mul_of_pos_left h (by positivity : 0 < 6*(q:ℤ)^2)]

private lemma edge (n b k : ℕ) (hb : 2 ≤ b) (hk : 5 ≤ k)
    (lo : (b+3)^(2*k) ≤ n) (hi : n < b^(2*k+1)) (big : 4*k^2+6*k < b+1) :
    let B := b+1
    let a := n%B
    let c := n%(B+1)
    let s := n/B%B
    let t := n/(B+1)%(B+1)
    a=c+1 →
    2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →
    2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →
    2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →
    ¬ ∀ i < 4, (Nat.digits (b+i) n).reverse = Nat.digits (b+i) n := by
  intro B a c s t hac ha ha' hc hc' hs ht all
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
  obtain ⟨_,ez⟩ := profile (m:=2) ki bi (by exact_mod_cast ab) (by exact_mod_cast hac)
    (Or.inr rfl) (by rw [sub_le_iff_le_add]; exact_mod_cast ha)
    (by exact_mod_cast hc')
    (by rw [sub_le_iff_le_add,sub_le_iff_le_add]; exact_mod_cast (show 2*B ≤ 2*s+2+k by omega))
    (Or.inr ⟨by exact_mod_cast (show s<B from Nat.mod_lt _ (by omega)),rfl⟩) (by positivity)
    (by rw [sub_self,zero_mul,zero_add]; exact_mod_cast ht) l u v w
  have hcz : c=n%(B+2)+2 := by omega
  let q := b+3
  let z := n%q
  have qdef : q = B+2 := rfl
  have hq : 3 ≤ q := by unfold q; omega
  have p := all 2 (by decide)
  have len := lengths (b+2) (by omega) (by omega)
  have bound : k*a < B := leftBound h4 big ha hs len p
  let E : ℤ := (B:ℤ)-(k:ℤ)*a
  have he : 1 ≤ E := by
    have e : (k:ℤ)*a < B := by exact_mod_cast bound
    unfold E; omega
  have hc : (k:ℤ)*c = (q:ℤ)-E-k-2 := by
    have eq : (a:ℤ) = (c:ℤ)+1 := by exact_mod_cast hac
    have eqq : (q:ℤ) = B+2 := by omega
    unfold E
    rw [eq,eqq]
    ring
  change c = z+2 at hcz
  have hz : (k:ℤ)*z = (q:ℤ)-E-3*k-2 := by
    have zz : (c:ℤ) = z+2 := by exact_mod_cast hcz
    rw [zz] at hc
    linarith
  have r := rightBound h4 hq E he hz
    (by rw [show q-1 = b+2 by unfold q; omega]; exact len)
    (by rw [show q-1 = b+2 by unfold q; omega]; exact p)
  have low : c*(q-1)^(2*k) ≤ n := by
    rw [show q-1 = b+2 by unfold q; omega]
    have a' : n/(b+2)^(2*k) = c := middle (by omega) hn len p
    rw [← a']
    exact Nat.div_mul_le_self _ _
  have upper : n/q^(2*k-1) = n/q%q + q*z := top q (by unfold q; omega) le_rfl
  exact impossible h4 (by omega) low upper E he hc hcz r

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro n B k _ hb hk lo hi big
  cases B with
  | zero => omega
  | succ b => exact edge n b k (by omega) hk lo hi big
