import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Exact H1 descendant of #382603. Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

private theorem replay_n_192147763154 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+474577299635) = 1694577218886*q+711865949453 := by
  exact affineEdge 1 1129718145924 474577299635 1694577218886 711865949453 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_192147763154 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+346416002815) = 1694577218886*q+711865949453 := by
  rw [show (61:ℕ)=59+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 346416002815 1236950581248 519624004223 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (59:ℕ)=57+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 519624004223 1855425871872 779436006335 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (57:ℕ)=55+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 779436006335 2783138807808 1169154009503 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (55:ℕ)=53+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 1169154009503 4174708211712 1753731014255 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (53:ℕ)=51+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 1753731014255 6262062317568 2630596521383 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (51:ℕ)=49+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 2630596521383 9393093476352 3945894782075 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=47+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 3945894782075 14089640214528 5918842173113 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (47:ℕ)=44+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14089640214528 5918842173113 10567230160896 4439131629835 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10567230160896 4439131629835 15850845241344 6658697444753 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 15850845241344 6658697444753 11888133931008 4994023083565 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=35+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 11888133931008 4994023083565 4458050224128 1872758656337 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4458050224128 1872758656337 3343537668096 1404568992253 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3343537668096 1404568992253 1253826625536 526713372095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1253826625536 526713372095 1880739938304 790070058143 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1880739938304 790070058143 2821109907456 1185105087215 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2821109907456 1185105087215 4231664861184 1777657630823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4231664861184 1777657630823 6347497291776 2666486446235 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6347497291776 2666486446235 9521245937664 3999729669353 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 9521245937664 3999729669353 7140934453248 2999797252015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7140934453248 2999797252015 10711401679872 4499695878023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 4499695878023 16067102519808 6749543817035 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 6749543817035 24100653779712 10124315725553 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 10124315725553 18075490334784 7593236794165 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 7593236794165 1694577218886 711865949453 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_192147763154 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=192147763154) :
    ∃ q : ℕ, n=1129718145924*q+474577299635 := by
  let k := n/282429536481
  have hk : n=282429536481*k+192147763154 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+192147763154 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+192147763154)%4=3 := by rw [←hk]; exact hb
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
    n = 282429536481*k+192147763154 := hk
    _ = 282429536481*(4*q+1)+192147763154 := by rw [hq]
    _ = 1129718145924*q+474577299635 := by ring

private theorem witness_192147763154 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=192147763154) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_192147763154 n hb hr
  refine ⟨824633720832*q+346416002815,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_192147763154,replay_m_192147763154]

private theorem replay_n_3861405500 (q : ℕ) :
    (collatzStep^[2]) (1129718145924*q+851150014943) = 1694577218886*q+1276725022415 := by
  exact affineEdge 1 1129718145924 851150014943 1694577218886 1276725022415 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_3861405500 (q : ℕ) :
    (collatzStep^[61]) (824633720832*q+621293909759) = 1694577218886*q+1276725022415 := by
  rw [show (61:ℕ)=59+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 824633720832 621293909759 1236950581248 931940864639 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (59:ℕ)=57+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1236950581248 931940864639 1855425871872 1397911296959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (57:ℕ)=55+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1855425871872 1397911296959 2783138807808 2096866945439 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (55:ℕ)=53+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2783138807808 2096866945439 4174708211712 3145300418159 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (53:ℕ)=51+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4174708211712 3145300418159 6262062317568 4717950627239 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (51:ℕ)=49+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6262062317568 4717950627239 9393093476352 7076925940859 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=47+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9393093476352 7076925940859 14089640214528 10615388911289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (47:ℕ)=44+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 14089640214528 10615388911289 10567230160896 7961541683467 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10567230160896 7961541683467 15850845241344 11942312525201 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 15850845241344 11942312525201 11888133931008 8956734393901 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=35+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 11888133931008 8956734393901 4458050224128 3358775397713 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4458050224128 3358775397713 3343537668096 2519081548285 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3343537668096 2519081548285 1253826625536 944655580607 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1253826625536 944655580607 1880739938304 1416983370911 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1880739938304 1416983370911 2821109907456 2125475056367 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2821109907456 2125475056367 4231664861184 3188212584551 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4231664861184 3188212584551 6347497291776 4782318876827 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6347497291776 4782318876827 9521245937664 7173478315241 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 9521245937664 7173478315241 7140934453248 5380108736431 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7140934453248 5380108736431 10711401679872 8070163104647 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10711401679872 8070163104647 16067102519808 12105244656971 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 16067102519808 12105244656971 24100653779712 18157866985457 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 24100653779712 18157866985457 18075490334784 13618400239093 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 18075490334784 13618400239093 1694577218886 1276725022415 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_3861405500 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=3861405500) :
    ∃ q : ℕ, n=1129718145924*q+851150014943 := by
  let k := n/282429536481
  have hk : n=282429536481*k+3861405500 := by
    calc
      n = n%282429536481+282429536481*(n/282429536481) := (Nat.mod_add_div n 282429536481).symm
      _ = 282429536481*k+3861405500 := by rw [hr, Nat.add_comm]
  have hh : (282429536481*k+3861405500)%4=3 := by rw [←hk]; exact hb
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
    n = 282429536481*k+3861405500 := hk
    _ = 282429536481*(4*q+3)+3861405500 := by rw [hq]
    _ = 1129718145924*q+851150014943 := by ring

private theorem witness_3861405500 (n : ℕ) (hb : n%4=3) (hr : n%282429536481=3861405500) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  obtain ⟨q,hq⟩ := crt_3861405500 n hb hr
  refine ⟨824633720832*q+621293909759,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 824633720832 ≤ 1129718145924)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_3861405500,replay_m_3861405500]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%282429536481=192147763154 ∨ n%282429536481=3861405500) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[61]) m := by
  rcases hr with h | h
  · exact witness_192147763154 n hb h
  · exact witness_3861405500 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969=1549517→n%7625597484987∉[6136096394462,3594230566133]→n%43046721=30247331→n%282429536481∉[192147763154,3861405500]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969=1549517→n%7625597484987∉[6136096394462,3594230566133]→n%43046721≠30247331→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut h762 g hfail
  by_cases hx : n%43046721=30247331
  · by_cases hr : n%282429536481∈([192147763154,3861405500]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,61,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut h762 hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut h762 hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
