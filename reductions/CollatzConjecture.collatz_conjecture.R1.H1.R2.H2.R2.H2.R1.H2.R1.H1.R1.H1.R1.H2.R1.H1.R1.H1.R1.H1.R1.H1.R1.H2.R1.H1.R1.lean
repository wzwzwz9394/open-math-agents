import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Exact H1 descendant of #382398. Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

private theorem replay_n_4738163 (q : ℕ) :
    (collatzStep^[2]) (516560652*q+4738163) = 774840978*q+7107245 := by
  exact affineEdge 1 516560652 4738163 774840978 7107245 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_4738163 (q : ℕ) :
    (collatzStep^[43]) (402653184*q+3693343) = 774840978*q+7107245 := by
  rw [show (43:ℕ)=41+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 402653184 3693343 603979776 5540015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (41:ℕ)=39+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 603979776 5540015 905969664 8310023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 905969664 8310023 1358954496 12465035 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1358954496 12465035 2038431744 18697553 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 2038431744 18697553 1528823808 14023165 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1528823808 14023165 573308928 5258687 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 573308928 5258687 859963392 7888031 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 859963392 7888031 1289945088 11832047 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1289945088 11832047 1934917632 17748071 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1934917632 17748071 2902376448 26622107 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2902376448 26622107 4353564672 39933161 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4353564672 39933161 3265173504 29949871 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3265173504 29949871 4897760256 44924807 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4897760256 44924807 7346640384 67387211 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7346640384 67387211 11019960576 101080817 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 11019960576 101080817 8264970432 75810613 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 8264970432 75810613 774840978 7107245 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_4738163 (n : ℕ) (hb : n%4=3) (hr : n%129140163=4738163) :
    ∃ q : ℕ, n=516560652*q+4738163 := by
  let k := n/129140163
  have hk : n=129140163*k+4738163 := by
    calc
      n = n%129140163+129140163*(n/129140163) := (Nat.mod_add_div n 129140163).symm
      _ = 129140163*k+4738163 := by rw [hr, Nat.add_comm]
  have hh : (129140163*k+4738163)%4=3 := by rw [←hk]; exact hb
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
    n = 129140163*k+4738163 := hk
    _ = 129140163*(4*q+0)+4738163 := by rw [hq]
    _ = 516560652*q+4738163 := by ring

private theorem witness_4738163 (n : ℕ) (hb : n%4=3) (hr : n%129140163=4738163) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[43]) m := by
  obtain ⟨q,hq⟩ := crt_4738163 n hb hr
  refine ⟨402653184*q+3693343,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 402653184 ≤ 516560652)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_4738163,replay_m_4738163]

private theorem replay_n_90831605 (q : ℕ) :
    (collatzStep^[2]) (516560652*q+349111931) = 774840978*q+523667897 := by
  exact affineEdge 1 516560652 349111931 774840978 523667897 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_90831605 (q : ℕ) :
    (collatzStep^[43]) (402653184*q+272128799) = 774840978*q+523667897 := by
  rw [show (43:ℕ)=41+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 402653184 272128799 603979776 408193199 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (41:ℕ)=39+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 603979776 408193199 905969664 612289799 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 905969664 612289799 1358954496 918434699 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1358954496 918434699 2038431744 1377652049 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 2038431744 1377652049 1528823808 1033239037 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1528823808 1033239037 573308928 387464639 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 573308928 387464639 859963392 581196959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 859963392 581196959 1289945088 871795439 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1289945088 871795439 1934917632 1307693159 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1934917632 1307693159 2902376448 1961539739 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2902376448 1961539739 4353564672 2942309609 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4353564672 2942309609 3265173504 2206732207 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3265173504 2206732207 4897760256 3310098311 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4897760256 3310098311 7346640384 4965147467 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7346640384 4965147467 11019960576 7447721201 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 11019960576 7447721201 8264970432 5585790901 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 8264970432 5585790901 774840978 523667897 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_90831605 (n : ℕ) (hb : n%4=3) (hr : n%129140163=90831605) :
    ∃ q : ℕ, n=516560652*q+349111931 := by
  let k := n/129140163
  have hk : n=129140163*k+90831605 := by
    calc
      n = n%129140163+129140163*(n/129140163) := (Nat.mod_add_div n 129140163).symm
      _ = 129140163*k+90831605 := by rw [hr, Nat.add_comm]
  have hh : (129140163*k+90831605)%4=3 := by rw [←hk]; exact hb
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
    n = 129140163*k+90831605 := hk
    _ = 129140163*(4*q+2)+90831605 := by rw [hq]
    _ = 516560652*q+349111931 := by ring

private theorem witness_90831605 (n : ℕ) (hb : n%4=3) (hr : n%129140163=90831605) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[43]) m := by
  obtain ⟨q,hq⟩ := crt_90831605 n hb hr
  refine ⟨402653184*q+272128799,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 402653184 ≤ 516560652)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_90831605,replay_m_90831605]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%129140163=4738163 ∨ n%129140163=90831605) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[43]) m := by
  rcases hr with h | h
  · exact witness_4738163 n hb h
  · exact witness_90831605 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441≠486635→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 g hfail
  by_cases hx : n%531441=486635
  · by_cases hr : n%129140163∈([4738163,90831605]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,43,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
