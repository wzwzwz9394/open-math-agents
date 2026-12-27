import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open CollatzConjecture
open scoped BigOperators

private theorem halve (x : ℕ) : collatzStep (2*x) = x := by
  simp [collatzStep]

private theorem halvePow (e x : ℕ) : (collatzStep^[e]) (2^e*x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_add_apply, Function.iterate_one]
    have he : 2^(e+1)*x = 2*(2^e*x) := by
      rw [pow_succ]
      ring
    rw [he, halve, ih]

-- One odd step and e halvings, uniformly for all q.
private theorem affineEdge (e a b c d q : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hc : 3*a = 2^e*c) (hd : 3*b+1 = 2^e*d) :
    (collatzStep^[e+1]) (a*q+b) = c*q+d := by
  have hp : (a*q+b)%2 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hb]
    simp
  have ho : ¬ Even (a*q+b) := by
    intro hh
    have hz := Nat.even_iff.mp hh
    omega
  have hcalc : 3*(a*q+b)+1 = 2^e*(c*q+d) := by
    calc
      3*(a*q+b)+1 = (3*a)*q+(3*b+1) := by ring
      _ = 2^e*c*q+2^e*d := by rw [hc,hd]
      _ = 2^e*(c*q+d) := by ring
  rw [Function.iterate_add_apply, Function.iterate_one,
    collatzStep, if_neg ho, hcalc, halvePow]

private theorem baseReplay (q : ℕ) : (collatzStep^[30]) (1572864*q+360063) = 3188646*q+729953 := by
  rw [show (30:ℕ)=28+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 5308416 1215215 7962624 1822823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 7962624 1822823 11943936 2734235 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 11943936 2734235 17915904 4101353 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide, Function.iterate_add_apply, affineEdge 2 17915904 4101353 13436928 3076015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 13436928 3076015 20155392 4614023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 20155392 4614023 30233088 6921035 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 30233088 6921035 45349632 10381553 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide, Function.iterate_add_apply, affineEdge 2 45349632 10381553 34012224 7786165 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 34012224 7786165 3188646 729953 q (by decide) (by decide) (by decide) (by decide)

private theorem edge (x y e : ℕ) (hx : x%2=1) (h : 3*x+1=2^e*y) :
    (collatzStep^[e+1]) x = y := by
  have ho : ¬ Even x := by
    intro hh
    have := Nat.even_iff.mp hh
    omega
  rw [Function.iterate_add_apply, Function.iterate_one, collatzStep, if_neg ho, h, halvePow]

private theorem seed (n : ℕ) (hb : n%4=3) (hr : n%531441=486635) :
    let a := (131072*n-142459)/177147
    a%4=3 ∧ (collatzStep^[30]) a=(collatzStep^[2]) n ∧ 177147*(13*a+3)+1320526=1703936*n := by
  let q0 := n/531441
  have hn0 : n=531441*q0+486635 := by
    calc
      n=n%531441+531441*(n/531441) := (Nat.mod_add_div n 531441).symm
      _=531441*q0+486635 := by rw [hr,Nat.add_comm]
  have hq0 : q0%4=0 := by
    rw [hn0,Nat.add_mod,Nat.mul_mod] at hb
    have hlt : q0%4<4 := Nat.mod_lt _ (by decide)
    have hcases : q0%4=0 ∨ q0%4=1 ∨ q0%4=2 ∨ q0%4=3 := by omega
    rcases hcases with hh | hh | hh | hh
    · exact hh
    · norm_num [hh] at hb
    · norm_num [hh] at hb
    · norm_num [hh] at hb
  let q := q0/4
  have hq : q0=4*q := by
    calc
      q0=q0%4+4*(q0/4) := (Nat.mod_add_div q0 4).symm
      _=4*q := by rw [hq0,zero_add]
  have hn' : n=2125764*q+486635 := by rw [hn0,hq]; ring
  let a := (131072*n-142459)/177147
  have ha : a=1572864*q+360063 := by
    have heq : 131072*n=177147*(1572864*q+360063)+142459 := by rw [hn']; ring
    dsimp [a]
    rw [heq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 177147)]
  have hmod : a%4=3 := by rw [ha,Nat.add_mod,Nat.mul_mod]; norm_num
  have hbase : (collatzStep^[30]) a=(collatzStep^[2]) n := by
    rw [ha,hn',baseReplay]
    symm
    exact affineEdge 1 2125764 486635 3188646 729953 q (by decide) (by decide) (by decide) (by decide)
  refine ⟨hmod,hbase,?_⟩
  change 177147*(13*a+3)+1320526=1703936*n
  rw [ha,hn']
  ring

private theorem odd_of_mod4 (x:ℕ) (h:x%4=3) : x%2=1 := by omega

private theorem oddStep (x : ℕ) (h : x%2=1) : collatzStep x = 3*x+1 := by
  rw [collatzStep, if_neg]
  intro he
  have hh := Nat.even_iff.mp he
  omega

private theorem inverseEdge (e x y : ℕ) (hy : y%2=1)
    (h : 3*y+1=2^e*x) : (collatzStep^[e+1]) y=x := by
  rw [Function.iterate_add_apply,Function.iterate_one,oddStep y hy,h,halvePow]

private theorem fEdge (x y : ℕ) (hx : x%2=1) (h : 3*y=16*x+3) :
    y%2=1 ∧ (collatzStep^[6]) y=collatzStep x := by
  have hy : y%2=1 := by omega
  have hL : (collatzStep^[3]) (4*x+1)=3*x+1 :=
    inverseEdge 2 (3*x+1) (4*x+1) (by omega) (by norm_num; ring)
  have hR : (collatzStep^[3]) y=4*x+1 :=
    inverseEdge 2 (4*x+1) y hy (by norm_num; omega)
  refine ⟨hy,?_⟩
  rw [show (6:ℕ)=3+3 by decide,Function.iterate_add_apply,hR,hL,oddStep x hx]


private theorem liftPower (r c : ℕ) :
    (collatzStep^[3*(r+1)]) (4^(r+1)*c+1) = 3*(3^r*c)+1 := by
  induction r generalizing c with
  | zero =>
    norm_num
    exact inverseEdge 2 (3*c+1) (4*c+1) (by omega) (by ring)
  | succ r ih =>
    have hy : (4^(r+1+1)*c+1)%2=1 := by rw [pow_succ]; simp [Nat.add_mod,Nat.mul_mod]
    have hR : (collatzStep^[3]) (4^(r+1+1)*c+1) = 4^(r+1)*(3*c)+1 :=
      inverseEdge 2 _ _ hy (by rw [pow_succ]; norm_num; ring)
    rw [show 3*(r+1+1)=3*(r+1)+3 by omega,Function.iterate_add_apply,hR,ih,pow_succ]
    ring

-- Generalized exact edges: F_r (r can even be zero), or positive-depth odd inverse.
private def Legal (x y : ℕ) : Prop :=
  (∃ r c : ℕ, x=3^r*c ∧ y=4^(r+1)*c+1) ∨
  (∃ e : ℕ, 0<e ∧ 3*y+1=2^e*x)

private theorem legal_reach (a : ℕ → ℕ) (j T v : ℕ)
    (ho : a 0%2=1) (ht : 0<T) (hs : (collatzStep^[T]) (a 0)=v)
    (hp : ∀ k < j, Legal (a k) (a (k+1))) :
    a j%2=1 ∧ ∃ U : ℕ, 0<U ∧ (collatzStep^[U]) (a j)=v := by
  induction j with
  | zero => exact ⟨ho,T,ht,hs⟩
  | succ j ih =>
    obtain ⟨hodd,U,hpos,hreach⟩ := ih (fun k hk => hp k (by omega))
    rcases hp j (by omega) with ⟨r,c,hx,hy⟩ | ⟨e,he,hR⟩
    · have hyo : a (j+1)%2=1 := by rw [hy,pow_succ]; simp [Nat.add_mod,Nat.mul_mod]
      have hr : (collatzStep^[3*(r+1)]) (a (j+1))=collatzStep (a j) := by
        rw [hy,liftPower,oddStep _ hodd,hx]
      refine ⟨hyo,U-1+3*(r+1),by omega,?_⟩
      rw [Function.iterate_add_apply,hr]
      change (collatzStep^[U-1]) ((collatzStep^[1]) (a j))=v
      rw [←Function.iterate_add_apply,show U-1+1=U by omega,hreach]
    · have hpow : ∃ q : ℕ, 2^e=2*q := by
        obtain ⟨e',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
        exact ⟨2^e',by rw [pow_succ]; ring⟩
      obtain ⟨q,hq⟩ := hpow
      have hyo : a (j+1)%2=1 := by
        have hmul : 2*q*a j=2*(q*a j) := by ring
        rw [hq,hmul] at hR
        omega
      have hs' := inverseEdge e (a j) (a (j+1)) hyo hR
      refine ⟨hyo,U+(e+1),by omega,?_⟩
      rw [Function.iterate_add_apply,hs',hreach]
private def WeightedEdge (x y : ℕ) (p q : ℝ) : Prop :=
  (∃ r c : ℕ, x = 3^r*c ∧ y = 4^(r+1)*c+1 ∧
    q*(4:ℝ)^(r+1) = p*(3:ℝ)^r) ∨
  (∃ e : ℕ, 0 < e ∧ 3*y+1 = 2^e*x ∧
    q*(2:ℝ)^e = 3*p)

private theorem step_budget (x y : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : WeightedEdge x y p q) :
    q*(5*(y:ℝ)+3)+p ≤ p*(5*(x:ℝ)+3) := by
  rcases h with ⟨r,c,hx,hy,hw⟩ | ⟨e,he,hxy,hw⟩
  · have hx' : (x:ℝ)=(3:ℝ)^r*(c:ℝ) := by exact_mod_cast hx
    have hy' : (y:ℝ)=(4:ℝ)^(r+1)*(c:ℝ)+1 := by exact_mod_cast hy
    have hpow : (3:ℝ)^r≤(4:ℝ)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have hq4 : 4*q≤p := by
      have h : (4*q)*(3:ℝ)^r≤p*(3:ℝ)^r := by
        calc
          (4*q)*(3:ℝ)^r = q*(4*(3:ℝ)^r) := by ring
          _ ≤ q*(4*(4:ℝ)^r) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by norm_num)) hq
          _ = q*(4:ℝ)^(r+1) := by rw [pow_succ]; ring
          _ = p*(3:ℝ)^r := hw
      exact le_of_mul_le_mul_right h (by positivity)
    have hmul : q*(y:ℝ)=p*(x:ℝ)+q := by
      rw [hx',hy']
      calc
        q*((4:ℝ)^(r+1)*(c:ℝ)+1) = (q*(4:ℝ)^(r+1))*(c:ℝ)+q := by ring
        _ = (p*(3:ℝ)^r)*(c:ℝ)+q := by rw [hw]
        _ = p*((3:ℝ)^r*(c:ℝ))+q := by ring
    nlinarith
  · have hxy' : 3*(y:ℝ)+1=(2:ℝ)^e*(x:ℝ) := by exact_mod_cast hxy
    have hpow : (2:ℝ)≤(2:ℝ)^e := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 1≤e)
    have hq2 : 2*q≤3*p := by
      calc
        2*q = q*2 := by ring
        _ ≤ q*(2:ℝ)^e := mul_le_mul_of_nonneg_left hpow hq
        _ = 3*p := hw
    have hmul : q*(3*(y:ℝ)+1)=3*p*(x:ℝ) := by
      rw [hxy']
      calc
        q*((2:ℝ)^e*(x:ℝ)) = (q*(2:ℝ)^e)*(x:ℝ) := by ring
        _ = 3*p*(x:ℝ) := by rw [hw]
    nlinarith

private theorem finite_budget (x : ℕ → ℕ) (w : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ i, 0 ≤ w i)
    (hstep : ∀ i<N, WeightedEdge (x i) (x (i+1)) (w i) (w (i+1))) :
    (∑ i ∈ Finset.range N, w i) + w N*(5*(x N:ℝ)+3) ≤ w 0*(5*(x 0:ℝ)+3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hb := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have he := step_budget (x N) (x (N+1)) (w N) (w (N+1))
      (hpos N) (hpos (N+1)) (hstep N (Nat.lt_succ_self N))
    rw [Finset.sum_range_succ]
    linarith


private theorem descent_certificate (x : ℕ → ℕ) (w : ℕ → ℝ) (N n : ℕ)
    (hpos : ∀ i, 0 ≤ w i) (hN : 0 < w N)
    (hstep : ∀ i<N, WeightedEdge (x i) (x (i+1)) (w i) (w (i+1)))
    (hcert : w 0*(5*(x 0:ℝ)+3) < (∑ i ∈ Finset.range N, w i) + w N*(5*(n:ℝ)+3)) :
    x N<n := by
  have h := finite_budget x w N hpos hstep
  by_contra! hn
  have hn' : (n:ℝ) ≤ (x N:ℝ) := by exact_mod_cast hn
  have hm : w N*(5*(n:ℝ)+3) ≤ w N*(5*(x N:ℝ)+3) :=
    mul_le_mul_of_nonneg_left (by linarith) hN.le
  linarith


def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323=486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323≠486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch a f hold g hfail
  have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  by_cases hcert : ∃ N:ℕ,∃ p:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧p 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,WeightedEdge (p i) (p (i+1)) (w i) (w (i+1)))∧0<p N∧p N%3≠0∧5*(p 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3)
  · obtain ⟨N,p,w,hN,hp0,hw0,hpos,hpath,hp,hcop,hbudget⟩ := hcert
    have hbudget' : w 0*(5*(p 0:ℝ)+3)<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3) := by rw [hw0,one_mul]; exact hbudget
    have hsmall := descent_certificate p w N n (fun i => (hpos i).le) (hpos N) hpath hbudget'
    obtain ⟨hm4,hseed,_⟩ := seed n h4 hbad
    rw [←hp0] at hm4 hseed
    have hl : ∀ i<N, Legal (p i) (p (i+1)) := by
      intro i hi
      rcases hpath i hi with ⟨r,c,hx,hy,_⟩ | ⟨e,he,hxy,_⟩
      · exact Or.inl ⟨r,c,hx,hy⟩
      · exact Or.inr ⟨e,he,hxy⟩
    obtain ⟨_,U,_,hre⟩ := legal_reach p N 30 ((collatzStep^[2]) n) (odd_of_mod4 _ hm4) (by decide) hseed hl
    exact Or.inr ⟨p N,2,U,hp,hsmall,hcop,hre.symm⟩
  · by_cases hr : n%1594323=486635
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch hold hr hcert hfail
    · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch hold hr hcert hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
