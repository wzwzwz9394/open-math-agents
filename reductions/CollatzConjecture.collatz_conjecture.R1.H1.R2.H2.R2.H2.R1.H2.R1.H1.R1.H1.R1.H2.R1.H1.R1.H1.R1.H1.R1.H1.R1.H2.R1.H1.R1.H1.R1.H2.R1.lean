import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Exact H2 descendant of #382603. Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

private theorem replay_n_1098443741 (q : ℕ) :
    (collatzStep^[2]) (4649045868*q+3422966675) = 6973568802*q+5134450013 := by
  exact affineEdge 1 4649045868 3422966675 6973568802 5134450013 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_1098443741 (q : ℕ) :
    (collatzStep^[48]) (3221225472*q+2371701151) = 6973568802*q+5134450013 := by
  rw [show (48:ℕ)=46+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3221225472 2371701151 4831838208 3557551727 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (46:ℕ)=44+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4831838208 3557551727 7247757312 5336327591 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7247757312 5336327591 10871635968 8004491387 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=40+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10871635968 8004491387 16307453952 12006737081 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (40:ℕ)=37+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 16307453952 12006737081 12230590464 9005052811 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 12230590464 9005052811 18345885696 13507579217 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 18345885696 13507579217 13759414272 10130684413 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 13759414272 10130684413 5159780352 3799006655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5159780352 3799006655 7739670528 5698509983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7739670528 5698509983 11609505792 8547764975 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 11609505792 8547764975 17414258688 12821647463 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 17414258688 12821647463 26121388032 19232471195 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 26121388032 19232471195 39182082048 28848706793 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 39182082048 28848706793 29386561536 21636530095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 29386561536 21636530095 44079842304 32454795143 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 44079842304 32454795143 66119763456 48682192715 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 66119763456 48682192715 99179645184 73023289073 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 99179645184 73023289073 74384733888 54767466805 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 74384733888 54767466805 6973568802 5134450013 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_1098443741 (n : ℕ) (hb : n%4=3) (hr : n%1162261467=1098443741) :
    ∃ q : ℕ, n=4649045868*q+3422966675 := by
  let k := n/1162261467
  have hk : n=1162261467*k+1098443741 := by
    calc
      n = n%1162261467+1162261467*(n/1162261467) := (Nat.mod_add_div n 1162261467).symm
      _ = 1162261467*k+1098443741 := by rw [hr, Nat.add_comm]
  have hh : (1162261467*k+1098443741)%4=3 := by rw [←hk]; exact hb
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
    n = 1162261467*k+1098443741 := hk
    _ = 1162261467*(4*q+2)+1098443741 := by rw [hq]
    _ = 4649045868*q+3422966675 := by ring

private theorem witness_1098443741 (n : ℕ) (hb : n%4=3) (hr : n%1162261467=1098443741) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[48]) m := by
  obtain ⟨q,hq⟩ := crt_1098443741 n hb hr
  refine ⟨3221225472*q+2371701151,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 3221225472 ≤ 4649045868)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_1098443741,replay_m_1098443741]

private theorem replay_n_323602763 (q : ℕ) :
    (collatzStep^[2]) (4649045868*q+323602763) = 6973568802*q+485404145 := by
  exact affineEdge 1 4649045868 323602763 6973568802 485404145 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_323602763 (q : ℕ) :
    (collatzStep^[48]) (3221225472*q+224217503) = 6973568802*q+485404145 := by
  rw [show (48:ℕ)=46+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3221225472 224217503 4831838208 336326255 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (46:ℕ)=44+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4831838208 336326255 7247757312 504489383 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7247757312 504489383 10871635968 756734075 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=40+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10871635968 756734075 16307453952 1135101113 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (40:ℕ)=37+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 16307453952 1135101113 12230590464 851325835 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 12230590464 851325835 18345885696 1276988753 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 18345885696 1276988753 13759414272 957741565 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 13759414272 957741565 5159780352 359153087 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5159780352 359153087 7739670528 538729631 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7739670528 538729631 11609505792 808094447 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 11609505792 808094447 17414258688 1212141671 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 17414258688 1212141671 26121388032 1818212507 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 26121388032 1818212507 39182082048 2727318761 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 39182082048 2727318761 29386561536 2045489071 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 29386561536 2045489071 44079842304 3068233607 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 44079842304 3068233607 66119763456 4602350411 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 66119763456 4602350411 99179645184 6903525617 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 99179645184 6903525617 74384733888 5177644213 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 74384733888 5177644213 6973568802 485404145 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_323602763 (n : ℕ) (hb : n%4=3) (hr : n%1162261467=323602763) :
    ∃ q : ℕ, n=4649045868*q+323602763 := by
  let k := n/1162261467
  have hk : n=1162261467*k+323602763 := by
    calc
      n = n%1162261467+1162261467*(n/1162261467) := (Nat.mod_add_div n 1162261467).symm
      _ = 1162261467*k+323602763 := by rw [hr, Nat.add_comm]
  have hh : (1162261467*k+323602763)%4=3 := by rw [←hk]; exact hb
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
    n = 1162261467*k+323602763 := hk
    _ = 1162261467*(4*q+0)+323602763 := by rw [hq]
    _ = 4649045868*q+323602763 := by ring

private theorem witness_323602763 (n : ℕ) (hb : n%4=3) (hr : n%1162261467=323602763) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[48]) m := by
  obtain ⟨q,hq⟩ := crt_323602763 n hb hr
  refine ⟨3221225472*q+224217503,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 3221225472 ≤ 4649045868)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_323602763,replay_m_323602763]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%1162261467=1098443741 ∨ n%1162261467=323602763) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[48]) m := by
  rcases hr with h | h
  · exact witness_1098443741 n hb h
  · exact witness_323602763 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969=3143840→n%1162261467∉[1098443741,323602763]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut g hfail
  by_cases hx : n%4782969=3143840
  · by_cases hr : n%1162261467∈([1098443741,323602763]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,48,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
