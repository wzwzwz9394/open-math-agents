import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Two terminal repairs from the preceding reduced class.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private theorem replay_n_85356068261 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+650215141223) = 1694577218886*q+975322711835 := by
  exact affineEdge 1 1129718145924 650215141223 1694577218886 975322711835 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_85356068261_prefix (q : ℕ) :
    (collatzStep^[30]) (824633720832*q+474622217215) = 1671768834048*q+962195227583 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 474622217215 1236950581248 711933325823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 711933325823 1855425871872 1067899988735 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 1067899988735 2783138807808 1601849983103 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 1601849983103 4174708211712 2402774974655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 2402774974655 6262062317568 3604162461983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 3604162461983 9393093476352 5406243692975 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 5406243692975 14089640214528 8109365539463 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14089640214528 8109365539463 21134460321792 12164048309195 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21134460321792 12164048309195 31701690482688 18246072463793 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=9+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 31701690482688 18246072463793 23776267862016 13684554347845 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=4+(4+1) by decide,
    Function.iterate_add_apply,affineEdge 4 23776267862016 13684554347845 4458050224128 2565853940221 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4458050224128 2565853940221 1671768834048 962195227583 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_85356068261_suffix (q : ℕ) :
    (collatzStep^[31]) (1671768834048*q+962195227583) = 1694577218886*q+975322711835 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1671768834048 962195227583 2507653251072 1443292841375 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2507653251072 1443292841375 3761479876608 2164939262063 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3761479876608 2164939262063 5642219814912 3247408893095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5642219814912 3247408893095 8463329722368 4871113339643 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8463329722368 4871113339643 12694994583552 7306670009465 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 12694994583552 7306670009465 9521245937664 5480002507099 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9521245937664 5480002507099 14281868906496 8220003760649 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14281868906496 8220003760649 10711401679872 6165002820487 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 6165002820487 16067102519808 9247504230731 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 9247504230731 24100653779712 13871256346097 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 13871256346097 18075490334784 10403442259573 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 10403442259573 1694577218886 975322711835 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_85356068261 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+474622217215) = 1694577218886*q+975322711835 := by
  rw [show (61:ℕ)=31+30 by decide,Function.iterate_add_apply,
    replay_m_85356068261_prefix,replay_m_85356068261_suffix]

private theorem crt_85356068261 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=85356068261) :
    ∃ q : ℕ, n=1129718145924*q+650215141223 := by
  let k := n/282429536481
  have hk : n=282429536481*k+85356068261 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+85356068261 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+85356068261)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=2 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · exact hc
    · norm_num [hc] at hh
  let q := k/4
  have hq : k=4*q+2 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+2 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 282429536481*k+85356068261 := hk
    _ = 282429536481*(4*q+2)+85356068261 := by rw [hq]
    _ = 1129718145924*q+650215141223 := by ring

private theorem witness_85356068261 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=85356068261) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_85356068261 n hb hr
  refine ⟨824633720832*q+474622217215,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_85356068261,replay_m_85356068261]

private theorem replay_n_179499247088 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+1026787856531) = 1694577218886*q+1540181784797 := by
  exact affineEdge 1 1129718145924 1026787856531 1694577218886 1540181784797 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_179499247088_prefix (q : ℕ) :
    (collatzStep^[30]) (824633720832*q+749500124159) = 1671768834048*q+1519451505599 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 749500124159 1236950581248 1124250186239 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 1124250186239 1855425871872 1686375279359 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 1686375279359 2783138807808 2529562919039 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 2529562919039 4174708211712 3794344378559 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 3794344378559 6262062317568 5691516567839 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 5691516567839 9393093476352 8537274851759 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 8537274851759 14089640214528 12805912277639 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14089640214528 12805912277639 21134460321792 19208868416459 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21134460321792 19208868416459 31701690482688 28813302624689 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=9+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 31701690482688 28813302624689 23776267862016 21609976968517 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=4+(4+1) by decide,
    Function.iterate_add_apply,affineEdge 4 23776267862016 21609976968517 4458050224128 4051870681597 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4458050224128 4051870681597 1671768834048 1519451505599 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_179499247088_suffix (q : ℕ) :
    (collatzStep^[31]) (1671768834048*q+1519451505599) = 1694577218886*q+1540181784797 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1671768834048 1519451505599 2507653251072 2279177258399 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2507653251072 2279177258399 3761479876608 3418765887599 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3761479876608 3418765887599 5642219814912 5128148831399 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5642219814912 5128148831399 8463329722368 7692223247099 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8463329722368 7692223247099 12694994583552 11538334870649 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 12694994583552 11538334870649 9521245937664 8653751152987 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9521245937664 8653751152987 14281868906496 12980626729481 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14281868906496 12980626729481 10711401679872 9735470047111 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 9735470047111 16067102519808 14603205070667 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 14603205070667 24100653779712 21904807606001 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 21904807606001 18075490334784 16428605704501 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 16428605704501 1694577218886 1540181784797 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_179499247088 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+749500124159) = 1694577218886*q+1540181784797 := by
  rw [show (61:ℕ)=31+30 by decide,Function.iterate_add_apply,
    replay_m_179499247088_prefix,replay_m_179499247088_suffix]

private theorem crt_179499247088 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=179499247088) :
    ∃ q : ℕ, n=1129718145924*q+1026787856531 := by
  let k := n/282429536481
  have hk : n=282429536481*k+179499247088 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+179499247088 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+179499247088)%4=3 := by rw [←hk]; exact hb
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
  refine ⟨q,?_⟩
  calc
    n = 282429536481*k+179499247088 := hk
    _ = 282429536481*(4*q+3)+179499247088 := by rw [hq]
    _ = 1129718145924*q+1026787856531 := by ring

private theorem witness_179499247088 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=179499247088) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_179499247088 n hb hr
  refine ⟨824633720832*q+749500124159,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_179499247088,replay_m_179499247088]

private theorem chain_bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%282429536481=85356068261 ∨ n%282429536481=179499247088) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  rcases hr with h | h
  · exact witness_85356068261 n hb h
  · exact witness_179499247088 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323≠797810→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold g hfail
  by_cases hregion : n%1594323=797810
  · by_cases hr : n%282429536481∈([85356068261,179499247088]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := chain_bridge_witness n h4 hr
      exact Or.inr ⟨m,2,61,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
