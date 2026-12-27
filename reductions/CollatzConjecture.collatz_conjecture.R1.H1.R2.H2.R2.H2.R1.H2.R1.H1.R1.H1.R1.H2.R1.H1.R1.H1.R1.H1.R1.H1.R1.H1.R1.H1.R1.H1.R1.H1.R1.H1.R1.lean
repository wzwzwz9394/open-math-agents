import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Arbitrarily many exact affine repeat-cut blocks and terminal contraction.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private theorem fourCases (a : ℕ) (h : a < 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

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

private theorem fgEdge (x y : ℕ) (hx : x%2=1) (h : 9*y=32*x+3) :
    y%2=1 ∧ (collatzStep^[8]) y=collatzStep x := by
  let z := (16*x+3)/3
  have hz : 3*z=16*x+3 := by dsimp [z]; omega
  have hy : y%2=1 := by omega
  have hR : (collatzStep^[2]) y=z :=
    inverseEdge 1 z y hy (by norm_num; omega)
  obtain ⟨_,hF⟩ := fEdge x z hx hz
  refine ⟨hy,?_⟩
  rw [show (8:ℕ)=6+2 by decide,Function.iterate_add_apply,hR,hF]

-- Any length of the exact affine recurrence, not only finite instances.
private theorem repeatedFG (a : ℕ → ℕ) (j v : ℕ)
    (hodd : a 0%2=1) (hstart : (collatzStep^[33]) (a 0)=v)
    (hpath : ∀ k<j, 9*a (k+1)=32*a k+3) :
    a j%2=1 ∧ (collatzStep^[33+7*j]) (a j)=v := by
  induction j with
  | zero => simpa using And.intro hodd hstart
  | succ j ih =>
    obtain ⟨ho,ht⟩ := ih (fun k hk => hpath k (by omega))
    obtain ⟨ho',he⟩ := fgEdge (a j) (a (j+1)) ho (hpath j (by omega))
    refine ⟨ho',?_⟩
    rw [show 33+7*(j+1)=(32+7*j)+8 by omega,Function.iterate_add_apply,he]
    change (collatzStep^[32+7*j]) ((collatzStep^[1]) (a j))=v
    rw [←Function.iterate_add_apply,show 32+7*j+1=33+7*j by omega,ht]

private theorem powThreeOdd (t : ℕ) : 3^t%2=1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ,Nat.mul_mod,ih] <;> decide

-- Terminal R_1 iteration represented by one exact arithmetic equation.
private theorem terminal (t x m : ℕ) (h : 3^t*(m+1)=2^t*(x+1)) :
    (collatzStep^[2*t]) m=x := by
  induction t generalizing x m with
  | zero =>
    simp at h
    simpa using h
  | succ t ih =>
    have hmod := congrArg (fun z : ℕ => z%2) h
    have hp : 2^(t+1)%2=0 := by rw [pow_succ,Nat.mul_mod]; omega
    change (3^(t+1)*(m+1))%2=(2^(t+1)*(x+1))%2 at hmod
    rw [Nat.mul_mod (3^(t+1)) (m+1) 2,Nat.mul_mod (2^(t+1)) (x+1) 2,powThreeOdd,hp] at hmod
    have hm : m%2=1 := by omega
    let z := (3*m+1)/2
    have hz : 2*z=3*m+1 := by dsimp [z]; omega
    have he : (collatzStep^[2]) m=z :=
      inverseEdge 1 z m hm (by norm_num; omega)
    have hc : 2*(3^t*(z+1))=2*(2^t*(x+1)) := calc
      _ = 3^t*(2*z+2) := by ring
      _ = 3^t*(3*(m+1)) := by rw [hz]; ring
      _ = 3^(t+1)*(m+1) := by rw [pow_succ]; ring
      _ = 2^(t+1)*(x+1) := h
      _ = _ := by rw [pow_succ]; ring
    have h' : 3^t*(z+1)=2^t*(x+1) := by omega
    rw [show 2*(t+1)=2*t+2 by omega,Function.iterate_add_apply,he,ih x z h']

private theorem arbitraryBridge (a : ℕ→ℕ) (j t m v : ℕ)
    (ho : a 0%2=1) (hs : (collatzStep^[33]) (a 0)=v)
    (hp : ∀ k<j,9*a (k+1)=32*a k+3) (hf : 3 ∣ a j)
    (hm : 3^(t+1)*(m+1)=2^t*(16*a j+6)) :
    (collatzStep^[38+7*j+2*t]) m=v := by
  obtain ⟨ha,ht⟩ := repeatedFG a j v ho hs hp
  let x := (16*a j+3)/3
  obtain ⟨d,hd⟩ := hf
  have hx : 3*x=16*a j+3 := by dsimp [x]; omega
  obtain ⟨_,he⟩ := fEdge (a j) x ha hx
  have hc : 3*(3^t*(m+1))=3*(2^t*(x+1)) := calc
    _ = 3^(t+1)*(m+1) := by rw [pow_succ]; ring
    _ = 2^t*(16*a j+6) := hm
    _ = 2^t*(3*x+3) := by rw [hx]
    _ = _ := by ring
  have h' : 3^t*(m+1)=2^t*(x+1) := by omega
  rw [Function.iterate_add_apply,terminal t x m h',
    show 38+7*j=(32+7*j)+6 by omega,Function.iterate_add_apply,he]
  change (collatzStep^[32+7*j]) ((collatzStep^[1]) (a j))=v
  rw [←Function.iterate_add_apply,show 32+7*j+1=33+7*j by omega,ht]

private theorem initialN (q : ℕ) :
    (collatzStep^[2]) (6377292*q+5580779) = 9565938*q+8371169 := by
  exact affineEdge 1 6377292 5580779 9565938 8371169 q (by decide) (by decide) (by decide) (by decide)

private theorem initialX (q : ℕ) :
    (collatzStep^[33]) (6291456*q+5505663) = 9565938*q+8371169 := by
  rw [show (33:ℕ)=31+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6291456 5505663 9437184 8258495 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9437184 8258495 14155776 12387743 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14155776 12387743 21233664 18581615 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21233664 18581615 31850496 27872423 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 31850496 27872423 47775744 41808635 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 47775744 41808635 71663616 62712953 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 71663616 62712953 53747712 47034715 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 53747712 47034715 80621568 70552073 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 80621568 70552073 60466176 52914055 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 60466176 52914055 90699264 79371083 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 90699264 79371083 136048896 119056625 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 136048896 119056625 102036672 89292469 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 102036672 89292469 9565938 8371169 q (by decide) (by decide) (by decide) (by decide)

private theorem initialBridge (n : ℕ) (hb : n%4=3) (hr : n%1594323=797810) :
    let x := (524288*n-409969)/531441
    x%2=1 ∧ (collatzStep^[33]) x=(collatzStep^[2]) n := by
  let k := n/1594323
  have hk : n=1594323*k+797810 := by
    calc
      n = n%1594323+1594323*(n/1594323) := (Nat.mod_add_div n 1594323).symm
      _ = 1594323*k+797810 := by rw [hr, Nat.add_comm]
  have hh : (1594323*k+797810)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=3 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · exact hc
  let q := k/4
  have hq : k=4*q+3 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+3 := by rw [hkmod,Nat.add_comm]
  have hn : n=6377292*q+5580779 := by
    calc
      n = 1594323*k+797810 := hk
      _ = 1594323*(4*q+3)+797810 := by rw [hq]
      _ = 6377292*q+5580779 := by ring
  change ((524288*n-409969)/531441)%2=1 ∧ (collatzStep^[33]) ((524288*n-409969)/531441)=(collatzStep^[2]) n
  have hraw : 524288*n=531441*(6291456*q+5505663)+409969 := by rw [hn]; ring
  have hsub : 524288*n-409969=531441*(6291456*q+5505663) := by rw [hraw]; simp
  have hx : (524288*n-409969)/531441=6291456*q+5505663 := by rw [hsub]; simp
  rw [hx]
  refine ⟨by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [initialX,hn,initialN]

private theorem noArithmeticWitness (n : ℕ)
    (hw : ¬ ∃ (a : ℕ→ℕ) (j t m : ℕ),
      a 0=(524288*n-409969)/531441 ∧ (∀ k<j,9*a (k+1)=32*a k+3) ∧
      (3 ∣ a j) ∧ (3^(t+1)*(m+1) = 2^t*(16*a j+6)) ∧ 0 < m ∧ m < n ∧ m%3 ≠ 0) :
    ∀ (a : ℕ→ℕ) (j t m : ℕ),
      a 0=(524288*n-409969)/531441 → (∀ k<j,9*a (k+1)=32*a k+3) →
      (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0) := by
  intro a j t m hs hp hd he
  by_cases hm0 : m=0
  · exact Or.inl hm0
  by_cases hnm : n ≤ m
  · exact Or.inr (Or.inl hnm)
  by_cases hd3 : m%3=0
  · exact Or.inr (Or.inr hd3)
  exact False.elim (hw ⟨a,j,t,m,hs,hp,hd,he,Nat.pos_of_ne_zero hm0,lt_of_not_ge hnm,hd3⟩)

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0)) → let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048≠859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0)) → let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev g hfail
  classical
  by_cases hw : ∃ (a : ℕ→ℕ) (j t m : ℕ),
      a 0=(524288*n-409969)/531441 ∧ (∀ k<j,9*a (k+1)=32*a k+3) ∧
      (3 ∣ a j) ∧ (3^(t+1)*(m+1) = 2^t*(16*a j+6)) ∧ 0 < m ∧ m < n ∧ m%3 ≠ 0
  · obtain ⟨a,j,t,m,hstart,hpath,hdiv,heq,hmpos,hmlt,hm3⟩ := hw
    have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
    obtain ⟨hodd,hseed⟩ := initialBridge n h4 hregion
    have ho : a 0%2=1 := by rw [hstart]; exact hodd
    have hs : (collatzStep^[33]) (a 0)=(collatzStep^[2]) n := by rw [hstart]; exact hseed
    have he := arbitraryBridge a j t m ((collatzStep^[2]) n) ho hs hpath hdiv heq
    exact Or.inr ⟨m,2,38+7*j+2*t,hmpos,hmlt,hm3,he.symm⟩
  · have hnone := noArithmeticWitness n hw
    by_cases hr : n%2048=859
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hr hnone hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hr hnone hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
