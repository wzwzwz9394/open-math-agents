import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open CollatzConjecture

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

private def f (x : ℕ) : ℕ := 16*(x/3)+1

private theorem f_equation (x : ℕ) (hx : x%3=0) : 3*f x=16*x+3 := by
  unfold f
  omega

private theorem f_pull (x : ℕ) (hx : x%3=0) (he : x%4=3 ∨ x%4=1) :
    (x%4=3 → (collatzStep^[7]) (f x)=(collatzStep^[2]) x) ∧
    (x%4=1 → (collatzStep^[8]) (f x)=(collatzStep^[3]) x) := by
  have hh := f_equation x hx
  have hodd : x%2=1 := by omega
  have hfo : f x%2=1 := by unfold f; omega
  have hfirst : (collatzStep^[3]) (f x)=4*x+1 := by
    apply edge _ _ 2 hfo
    norm_num
    omega
  have ho : (4*x+1)%2=1 := by omega
  constructor
  · intro h
    rw [show (7:ℕ)=4+3 by decide, Function.iterate_add_apply,hfirst]
    have hrel : (collatzStep^[4]) (4*x+1)=(3*x+1)/2 := by
      apply edge _ _ 3 ho
      norm_num
      omega
    rw [hrel]
    symm
    apply edge _ _ 1 hodd
    norm_num
    omega
  · intro h
    rw [show (8:ℕ)=5+3 by decide, Function.iterate_add_apply,hfirst]
    have hrel : (collatzStep^[5]) (4*x+1)=(3*x+1)/4 := by
      apply edge _ _ 4 ho
      norm_num
      omega
    rw [hrel]
    symm
    apply edge _ _ 2 hodd
    norm_num
    omega

private theorem f_prefix (a k : ℕ) (ha : a%4=3)
    (hchain : ∀ j<k,(f^[j]) a%3=0) :
    (collatzStep^[30+5*k]) ((f^[k]) a)=(collatzStep^[30]) a ∧
    3^k*(13*((f^[k]) a)+3)=16^k*(13*a+3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hrep,hlin⟩ := ih (fun j hj => hchain j (by omega))
    have hdiv := hchain k (by omega)
    rw [Function.iterate_succ_apply']
    have he : (f^[k]) a%4=3 ∨ (f^[k]) a%4=1 := by
      cases k with
      | zero => simpa using Or.inl ha
      | succ k =>
        right
        rw [Function.iterate_succ_apply']
        unfold f
        omega
    obtain ⟨h1,h2⟩ := f_pull ((f^[k]) a) hdiv he
    constructor
    · rcases he with hm | hm
      · rw [show 30+5*(k+1)=28+5*k+7 by omega,Function.iterate_add_apply,h1 hm]
        rw [←Function.iterate_add_apply,show 28+5*k+2=30+5*k by omega,hrep]
      · rw [show 30+5*(k+1)=27+5*k+8 by omega,Function.iterate_add_apply,h2 hm]
        rw [←Function.iterate_add_apply,show 27+5*k+3=30+5*k by omega,hrep]
    · have hh := f_equation ((f^[k]) a) hdiv
      rw [pow_succ,pow_succ]
      calc
        3^k*3*(13*f ((f^[k]) a)+3) = 16*(3^k*(13*((f^[k]) a)+3)) := by
          have hh' : 3*(13*f ((f^[k]) a)+3)=16*(13*((f^[k]) a)+3) := by omega
          rw [mul_assoc,hh']
          ring
        _ = 16^k*16*(13*a+3) := by rw [hlin]; ring

private theorem terminal (t z : ℕ) (hz : 0<z) (he : z%2=0) :
    (collatzStep^[2*t]) (2^t*z-1)=3^t*z-1 := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    have hp : 0<2^t*z := Nat.mul_pos (pow_pos (by decide) _) hz
    have hh : (2^(t+1)*z-1)%2=1 := by
      rw [pow_succ]
      have h : 2^t*2*z=2*(2^t*z) := by ring
      rw [h]
      omega
    have hstep : (collatzStep^[2]) (2^(t+1)*z-1)=2^t*(3*z)-1 := by
      apply edge _ _ 1 hh
      norm_num [pow_succ]
      rw [show 2^t*2*z=2*(2^t*z) by ring,show 2^t*(3*z)=3*(2^t*z) by ring]
      have hp3 : 0<2^t*(3*z) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
      omega
    rw [show 2*(t+1)=2*t+2 by omega,Function.iterate_add_apply,hstep]
    have H := ih (3*z) (by omega) (by omega)
    rw [H,pow_succ,mul_assoc]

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

private theorem two_le_of_pos_even (z : ℕ) (hz : 0<z) (he : z%2=0) : 2≤z := by omega

private theorem certWitness (n : ℕ) (hb : n%4=3) (hr : n%531441=486635)
    (k t z : ℕ) (hk : 0<k) (ht : 0<t) (hz : 0<z) (hze : z%2=0)
    (hchain : ∀ j<k,(f^[j]) ((131072*n-142459)/177147)%3=0)
    (hterm : (f^[k]) ((131072*n-142459)/177147)+1=3^t*z)
    (hslope : 131072*16^k*2^t≤177147*3^(k+t))
    (hcop : (2^t*z-1)%3≠0) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[i]) n = (collatzStep^[j]) m := by
  let a := (131072*n-142459)/177147
  obtain ⟨hmod,hbase,hbig⟩ := seed n hb hr
  change a%4=3 at hmod
  change (collatzStep^[30]) a=(collatzStep^[2]) n at hbase
  change 177147*(13*a+3)+1320526=1703936*n at hbig
  obtain ⟨hrep,hlin⟩ := f_prefix a k hmod hchain
  have hpow : 0<3^k := pow_pos (by decide) _
  have hpow2 : 0<2^t := pow_pos (by decide) _
  have hline : 13*3^(k+t)*z=16^k*(13*a+3)+10*3^k := by
    rw [pow_add]
    calc
      13*(3^k*3^t)*z = 3^k*(13*(3^t*z)) := by ring
      _ = 3^k*(13*((f^[k]) a+1)) := by rw [←hterm]
      _ = 3^k*(13*((f^[k]) a)+3)+10*3^k := by ring
      _ = 16^k*(13*a+3)+10*3^k := by rw [hlin]
  have haux : 1771470*3^k≤1320526*16^k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [pow_succ,pow_succ]
    have hle : 3^l≤16^l := Nat.pow_le_pow_left (by decide) _
    calc
      1771470*(3^l*3) = 5314410*3^l := by ring
      _ ≤ 21128416*16^l := Nat.mul_le_mul (by decide) hle
      _ = 1320526*(16^l*16) := by ring
  have hbound : 177147*(13*3^(k+t)*z)≤1703936*16^k*n := by
    rw [hline]
    calc
      177147*(16^k*(13*a+3)+10*3^k) = 16^k*(177147*(13*a+3))+1771470*3^k := by ring
      _ ≤ 16^k*(177147*(13*a+3))+1320526*16^k := Nat.add_le_add_left haux _
      _ = 16^k*(177147*(13*a+3)+1320526) := by ring
      _ = 1703936*16^k*n := by rw [hbig]; ring
  have hbound2 : (177147*13*3^(k+t))*(2^t*z)≤(177147*13*3^(k+t))*n := by
    calc
      _ = (177147*(13*3^(k+t)*z))*2^t := by ring
      _ ≤ (1703936*16^k*n)*2^t := Nat.mul_le_mul_right _ hbound
      _ = 13*n*(131072*16^k*2^t) := by ring
      _ ≤ 13*n*(177147*3^(k+t)) := Nat.mul_le_mul_left _ hslope
      _ = _ := by ring
  have hle : 2^t*z≤n := (Nat.le_of_mul_le_mul_left hbound2 (by positivity))
  have hzz : 2≤z := two_le_of_pos_even z hz hze
  have htwo : 2≤2^t*z := Nat.mul_le_mul (Nat.succ_le_of_lt hpow2) hzz
  have hprod : 1<2^t*z := htwo
  have hter := terminal t z hz hze
  have hter' : (collatzStep^[2*t]) (2^t*z-1)=(f^[k]) a := by
    rw [hter,←hterm,Nat.add_sub_cancel]
  refine ⟨2^t*z-1,2,30+5*k+2*t,Nat.sub_pos_of_lt hprod,lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) hle,hcop,?_⟩
  rw [Function.iterate_add_apply,hter',hrep,hbase]

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323=1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx g hfail
  have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  let a : ℕ := (131072*n-142459)/177147
  by_cases hcert : ∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0
  · obtain ⟨k,t,z,hk,ht,hz,hze,hchain,hterm,hslope,hcop⟩  := hcert
    exact Or.inr (certWitness n h4 hbad k t z hk ht hz hze hchain hterm hslope hcop)
  · by_cases hr : n%1594323=1018076
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hr hcert hfail
    · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hr hcert hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
