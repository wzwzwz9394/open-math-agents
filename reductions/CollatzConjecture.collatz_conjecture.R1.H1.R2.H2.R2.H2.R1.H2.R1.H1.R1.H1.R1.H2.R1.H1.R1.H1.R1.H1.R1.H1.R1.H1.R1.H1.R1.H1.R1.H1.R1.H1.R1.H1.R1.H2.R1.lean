import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Arbitrarily long F/G paths, repeated R2/G/F blocks, and arbitrary terminal R1 contraction.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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


-- The arbitrary-length deterministic affine F/G word.
private theorem arbitraryFG (a : ℕ → ℕ) (j v : ℕ)
    (ho : a 0%2=1) (hs : (collatzStep^[33]) (a 0)=v)
    (hp : ∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) :
    a j%2=1 ∧ ∃ T : ℕ, 0 < T ∧ (collatzStep^[T]) (a j)=v := by
  induction j with
  | zero => exact ⟨ho,33,by decide,hs⟩
  | succ j ih =>
    obtain ⟨hodd,T,hpos,hreach⟩ := ih (fun k hk => hp k (by omega))
    rcases hp j (by omega) with hf | hg
    · obtain ⟨hy,he⟩ := fEdge (a j) (a (j+1)) hodd hf
      refine ⟨hy,T+5,by omega,?_⟩
      rw [show T+5=(T-1)+6 by omega,Function.iterate_add_apply,he]
      change (collatzStep^[T-1]) ((collatzStep^[1]) (a j))=v
      rw [←Function.iterate_add_apply,show T-1+1=T by omega,hreach]
    · have hy : a (j+1)%2=1 := by omega
      have he : (collatzStep^[2]) (a (j+1))=a j :=
        inverseEdge 1 (a j) (a (j+1)) hy (by norm_num; omega)
      exact ⟨hy,T+2,by omega,by rw [Function.iterate_add_apply,he,hreach]⟩

private theorem root41ArbitraryFG (n : ℕ) (a : ℕ → ℕ) (j : ℕ)
    (hb : n%4=3) (hr : n%1594323=797810)
    (hseed : a 0=(524288*n-409969)/531441)
    (hp : ∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) :
    a j%2=1 ∧ ∃ T : ℕ, 0 < T ∧ (collatzStep^[T]) (a j)=(collatzStep^[2]) n := by
  obtain ⟨hodd,hstart⟩ := initialBridge n hb hr
  exact arbitraryFG a j ((collatzStep^[2]) n) (by rw [hseed];exact hodd)
    (by rw [hseed];exact hstart) hp


-- One R2/G/F block; arithmetic requires x mod 27 = 4.
private theorem blockEdge (x y : ℕ) (hx : x%2=1)
    (h : 27*y+53=128*x) :
    y%2=1 ∧ (collatzStep^[10]) y=x := by
  have hx27 : x%27=4 := by omega
  let r := (4*x-1)/3
  let g := (8*x-5)/9
  have hR : 3*r+1=4*x := by dsimp [r]; omega
  have hG : 3*g+1=2*r := by dsimp [g,r]; omega
  have hF : 3*y=16*g+3 := by dsimp [g]; omega
  have hr : r%2=1 := by omega
  have hg : g%2=1 := by omega
  have hRe : (collatzStep^[3]) r=x :=
    inverseEdge 2 x r hr (by norm_num; exact hR)
  have hGe : (collatzStep^[2]) g=r :=
    inverseEdge 1 r g hg (by norm_num; exact hG)
  obtain ⟨hy,hFe⟩ := fEdge g y hg hF
  refine ⟨hy,?_⟩
  have h7 : (collatzStep^[7]) y=r := by
    rw [show (7:ℕ)=1+6 by decide,Function.iterate_add_apply,hFe]
    change (collatzStep^[1]) ((collatzStep^[1]) g)=r
    rw [←Function.iterate_add_apply,show (1:ℕ)+1=2 by decide,hGe]
  rw [show (10:ℕ)=3+7 by decide,Function.iterate_add_apply,h7,hRe]

private theorem blockChain (b : ℕ→ℕ) (s : ℕ) (ho : b 0%2=1)
    (hp : ∀ k<s, 27*b (k+1)+53=128*b k) :
    b s%2=1 ∧ (collatzStep^[10*s]) (b s)=b 0 := by
  induction s with
  | zero => simp [ho]
  | succ s ih =>
    obtain ⟨hodd,hreach⟩ := ih (fun k hk => hp k (by omega))
    obtain ⟨hy,hr⟩ := blockEdge (b s) (b (s+1)) hodd (hp s (by omega))
    refine ⟨hy,?_⟩
    rw [show 10*(s+1)=10*s+10 by omega,Function.iterate_add_apply,hr,hreach]

-- One ordinary R2 inverse after the F/G path, followed by any finite R1 word.
private theorem terminalReach (a b : ℕ → ℕ) (j t T v : ℕ)
    (hs : (collatzStep^[T]) (a j)=v) (hR : 3*b 0+1=4*a j)
    (hp : ∀ k < t, 3*b (k+1)+1=2*b k) :
    (collatzStep^[T+3+2*t]) (b t)=v := by
  have hb : b 0%2=1 := by omega
  have hr : (collatzStep^[3]) (b 0)=a j :=
    inverseEdge 2 (a j) (b 0) hb (by norm_num; exact hR)
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Function.iterate_add_apply,hr,hs]
  | succ t ih =>
    have hstep := hp t (by omega)
    have hb' : b (t+1)%2=1 := by omega
    have hr' : (collatzStep^[2]) (b (t+1))=b t :=
      inverseEdge 1 (b t) (b (t+1)) hb' (by norm_num; exact hstep)
    rw [show T+3+2*(t+1)=T+3+2*t+2 by omega,Function.iterate_add_apply,hr']
    exact ih (fun k hk => hp k (by omega))

private theorem terminalNone (n : ℕ)
    (hw : ¬ ∃ (a b c : ℕ→ℕ) (j s t : ℕ), a 0=(524288*n-409969)/531441 ∧
      (∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) ∧
      b 0=a j ∧ (∀ k<s,27*b (k+1)+53=128*b k) ∧
      3*c 0+1=4*b s ∧ (∀ k<t,3*c (k+1)+1=2*c k) ∧
      0 < c t ∧ c t < n ∧ c t%3 ≠ 0) :
    ∀ (a b c : ℕ→ℕ) (j s t : ℕ), a 0=(524288*n-409969)/531441 →
      (∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) →
      b 0=a j → (∀ k<s,27*b (k+1)+53=128*b k) →
      3*c 0+1=4*b s → (∀ k<t,3*c (k+1)+1=2*c k) →
      (c t=0 ∨ n≤c t ∨ c t%3=0) := by
  intro a b c j s t hs hp h0 hb hR hG
  by_cases hz : c t=0
  · exact Or.inl hz
  by_cases hle : n≤c t
  · exact Or.inr (Or.inl hle)
  by_cases h3 : c t%3=0
  · exact Or.inr (Or.inr h3)
  exact False.elim (hw ⟨a,b,c,j,s,t,hs,hp,h0,hb,hR,hG,Nat.pos_of_ne_zero hz,lt_of_not_ge hle,h3⟩)

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0)) → n%16384≠859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0)) → n%94143178827=8337512777→(∀ (a b c : ℕ→ℕ) (j s t : ℕ),a 0=(524288*n-409969)/531441→(∀ k<j,3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k)→b 0=a j→(∀ k<s,27*b (k+1)+53=128*b k)→3*c 0+1=4*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0 ∨ n≤c t ∨ c t%3=0))→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0)) → n%16384≠859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0)) → n%94143178827≠8337512777→(∀ (a b c : ℕ→ℕ) (j s t : ℕ),a 0=(524288*n-409969)/531441→(∀ k<j,3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k)→b 0=a j→(∀ k<s,27*b (k+1)+53=128*b k)→3*c 0+1=4*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0 ∨ n≤c t ∨ c t%3=0))→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone g hfail
  classical
  by_cases hw : ∃ (a b c : ℕ→ℕ) (j s t : ℕ), a 0=(524288*n-409969)/531441 ∧
      (∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) ∧
      b 0=a j ∧ (∀ k<s,27*b (k+1)+53=128*b k) ∧
      3*c 0+1=4*b s ∧ (∀ k<t,3*c (k+1)+1=2*c k) ∧
      0 < c t ∧ c t < n ∧ c t%3 ≠ 0
  · obtain ⟨a,b,c,j,s,t,hs,hp,hb0,hblock,hR,hG,hpos,hlt,h3⟩ := hw
    have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
    obtain ⟨hodd,T,_,he⟩ := root41ArbitraryFG n a j h4 hregion hs hp
    obtain ⟨_, hchain⟩ := blockChain b s (by rw [hb0]; exact hodd) hblock
    have hmeet : (collatzStep^[T+10*s]) (b s)=(collatzStep^[2]) n := by
      rw [Function.iterate_add_apply,hchain,hb0,he]
    have hterm := terminalReach b c s t (T+10*s) ((collatzStep^[2]) n) hmeet hR hG
    exact Or.inr ⟨c t,2,T+10*s+3+2*t,hpos,hlt,h3,hterm.symm⟩
  · have hterm := terminalNone n hw
    by_cases hs : n%94143178827=8337512777
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hs hterm hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hs hterm hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
