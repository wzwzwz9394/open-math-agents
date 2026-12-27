import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Short unsuccessful contraction between two terminal repairs.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private theorem replay_n_38211937151 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+38211937151) = 1694577218886*q+57317905727 := by
  exact affineEdge 1 1129718145924 38211937151 1694577218886 57317905727 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_38211937151_prefix (q : ℕ) :
    (collatzStep^[30]) (824633720832*q+27892666879) = 1671768834048*q+56546427839 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 27892666879 1236950581248 41839000319 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 41839000319 1855425871872 62758500479 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 62758500479 2783138807808 94137750719 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 94137750719 4174708211712 141206626079 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 141206626079 6262062317568 211809939119 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 211809939119 9393093476352 317714908679 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 317714908679 14089640214528 476572363019 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14089640214528 476572363019 21134460321792 714858544529 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=11+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 21134460321792 714858544529 15850845241344 536143908397 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=7+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 15850845241344 536143908397 5944066965504 201053965649 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 5944066965504 201053965649 4458050224128 150790474237 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4458050224128 150790474237 1671768834048 56546427839 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_38211937151_suffix (q : ℕ) :
    (collatzStep^[31]) (1671768834048*q+56546427839) = 1694577218886*q+57317905727 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1671768834048 56546427839 2507653251072 84819641759 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2507653251072 84819641759 3761479876608 127229462639 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3761479876608 127229462639 5642219814912 190844193959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5642219814912 190844193959 8463329722368 286266290939 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8463329722368 286266290939 12694994583552 429399436409 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 12694994583552 429399436409 9521245937664 322049577307 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9521245937664 322049577307 14281868906496 483074365961 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14281868906496 483074365961 10711401679872 362305774471 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 362305774471 16067102519808 543458661707 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 543458661707 24100653779712 815187992561 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 815187992561 18075490334784 611390994421 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 611390994421 1694577218886 57317905727 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_38211937151 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+27892666879) = 1694577218886*q+57317905727 := by
  rw [show (61:ℕ)=31+30 by decide,Function.iterate_add_apply,
    replay_m_38211937151_prefix,replay_m_38211937151_suffix]

private theorem crt_38211937151 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=38211937151) :
    ∃ q : ℕ, n=1129718145924*q+38211937151 := by
  let k := n/282429536481
  have hk : n=282429536481*k+38211937151 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+38211937151 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+38211937151)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=0 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · exact hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · norm_num [hc] at hh
  let q := k/4
  have hq : k=4*q+0 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+0 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 282429536481*k+38211937151 := hk
    _ = 282429536481*(4*q+0)+38211937151 := by rw [hq]
    _ = 1129718145924*q+38211937151 := by ring

private theorem witness_38211937151 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=38211937151) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_38211937151 n hb hr
  refine ⟨824633720832*q+27892666879,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_38211937151,replay_m_38211937151]

private theorem replay_n_132355115978 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+414784652459) = 1694577218886*q+622176978689 := by
  exact affineEdge 1 1129718145924 414784652459 1694577218886 622176978689 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_132355115978_prefix (q : ℕ) :
    (collatzStep^[30]) (824633720832*q+302770573823) = 1671768834048*q+613802705855 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 302770573823 1236950581248 454155860735 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 454155860735 1855425871872 681233791103 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 681233791103 2783138807808 1021850686655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 1021850686655 4174708211712 1532776029983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 1532776029983 6262062317568 2299164044975 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 2299164044975 9393093476352 3448746067463 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 3448746067463 14089640214528 5173119101195 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14089640214528 5173119101195 21134460321792 7759678651793 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=11+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 21134460321792 7759678651793 15850845241344 5819758988845 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=7+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 15850845241344 5819758988845 5944066965504 2182409620817 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 5944066965504 2182409620817 4458050224128 1636807215613 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4458050224128 1636807215613 1671768834048 613802705855 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_132355115978_suffix (q : ℕ) :
    (collatzStep^[31]) (1671768834048*q+613802705855) = 1694577218886*q+622176978689 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1671768834048 613802705855 2507653251072 920704058783 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2507653251072 920704058783 3761479876608 1381056088175 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3761479876608 1381056088175 5642219814912 2071584132263 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5642219814912 2071584132263 8463329722368 3107376198395 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8463329722368 3107376198395 12694994583552 4661064297593 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 12694994583552 4661064297593 9521245937664 3495798223195 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9521245937664 3495798223195 14281868906496 5243697334793 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14281868906496 5243697334793 10711401679872 3932773001095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 3932773001095 16067102519808 5899159501643 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 5899159501643 24100653779712 8848739252465 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 8848739252465 18075490334784 6636554439349 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 6636554439349 1694577218886 622176978689 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_132355115978 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+302770573823) = 1694577218886*q+622176978689 := by
  rw [show (61:ℕ)=31+30 by decide,Function.iterate_add_apply,
    replay_m_132355115978_prefix,replay_m_132355115978_suffix]

private theorem crt_132355115978 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=132355115978) :
    ∃ q : ℕ, n=1129718145924*q+414784652459 := by
  let k := n/282429536481
  have hk : n=282429536481*k+132355115978 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+132355115978 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+132355115978)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=1 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · exact hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
  let q := k/4
  have hq : k=4*q+1 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+1 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 282429536481*k+132355115978 := hk
    _ = 282429536481*(4*q+1)+132355115978 := by rw [hq]
    _ = 1129718145924*q+414784652459 := by ring

private theorem witness_132355115978 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=132355115978) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_132355115978 n hb hr
  refine ⟨824633720832*q+302770573823,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_132355115978,replay_m_132355115978]

private theorem cut_bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%282429536481=38211937151 ∨ n%282429536481=132355115978) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  rcases hr with h | h
  · exact witness_38211937151 n hb h
  · exact witness_132355115978 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969≠797810→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev g hfail
  by_cases hbranch : n%4782969=797810
  · by_cases hr : n%282429536481∈([38211937151,132355115978]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := cut_bridge_witness n h4 hr
      exact Or.inr ⟨m,2,61,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hbranch hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hbranch hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
