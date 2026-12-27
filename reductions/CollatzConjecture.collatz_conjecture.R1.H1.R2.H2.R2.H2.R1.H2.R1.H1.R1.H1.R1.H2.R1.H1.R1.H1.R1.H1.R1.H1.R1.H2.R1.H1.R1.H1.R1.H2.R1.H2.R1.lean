import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

private theorem replay_n_16836006074 (q : ℕ) :
    (collatzStep^[2]) (125524238436*q+48217065683) = 188286357654*q+72325598525 := by
  exact affineEdge 1 125524238436 48217065683 188286357654 72325598525 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_16836006074 (q : ℕ) :
    (collatzStep^[56]) (103079215104*q+39595359007) = 188286357654*q+72325598525 := by
  rw [show (56:ℕ)=54+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 103079215104 39595359007 154618822656 59393038511 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (54:ℕ)=52+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 154618822656 59393038511 231928233984 89089557767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (52:ℕ)=50+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 231928233984 89089557767 347892350976 133634336651 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (50:ℕ)=48+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 347892350976 133634336651 521838526464 200451504977 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (48:ℕ)=45+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 521838526464 200451504977 391378894848 150338628733 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (45:ℕ)=41+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 391378894848 150338628733 146767085568 56376985775 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (41:ℕ)=39+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 146767085568 56376985775 220150628352 84565478663 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 220150628352 84565478663 330225942528 126848217995 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 330225942528 126848217995 495338913792 190272326993 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 495338913792 190272326993 371504185344 142704245245 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 371504185344 142704245245 139314069504 53514091967 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 139314069504 53514091967 208971104256 80271137951 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 208971104256 80271137951 313456656384 120406706927 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 313456656384 120406706927 470184984576 180610060391 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 470184984576 180610060391 705277476864 270915090587 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 705277476864 270915090587 1057916215296 406372635881 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1057916215296 406372635881 793437161472 304779476911 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 793437161472 304779476911 1190155742208 457169215367 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1190155742208 457169215367 1785233613312 685753823051 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1785233613312 685753823051 2677850419968 1028630734577 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 2677850419968 1028630734577 2008387814976 771473050933 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 2008387814976 771473050933 188286357654 72325598525 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_16836006074 (n : ℕ) (hb : n%4=3) (hr : n%31381059609=16836006074) :
    ∃ q : ℕ, n=125524238436*q+48217065683 := by
  let k := n/31381059609
  have hk : n=31381059609*k+16836006074 := by
    calc
      n = n%31381059609+31381059609*(n/31381059609) := (Nat.mod_add_div n 31381059609).symm
      _ = 31381059609*k+16836006074 := by rw [hr, Nat.add_comm]
  have hh : (31381059609*k+16836006074)%4=3 := by rw [←hk]; exact hb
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
    n = 31381059609*k+16836006074 := hk
    _ = 31381059609*(4*q+1)+16836006074 := by rw [hq]
    _ = 125524238436*q+48217065683 := by ring

private theorem witness_16836006074 (n : ℕ) (hb : n%4=3) (hr : n%31381059609=16836006074) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[56]) m := by
  obtain ⟨q,hq⟩ := crt_16836006074 n hb hr
  refine ⟨103079215104*q+39595359007,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 103079215104 ≤ 125524238436)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_16836006074,replay_m_16836006074]

private theorem replay_n_6375652871 (q : ℕ) :
    (collatzStep^[2]) (125524238436*q+6375652871) = 188286357654*q+9563479307 := by
  exact affineEdge 1 125524238436 6375652871 188286357654 9563479307 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_6375652871 (q : ℕ) :
    (collatzStep^[56]) (103079215104*q+5235620639) = 188286357654*q+9563479307 := by
  rw [show (56:ℕ)=54+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 103079215104 5235620639 154618822656 7853430959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (54:ℕ)=52+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 154618822656 7853430959 231928233984 11780146439 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (52:ℕ)=50+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 231928233984 11780146439 347892350976 17670219659 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (50:ℕ)=48+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 347892350976 17670219659 521838526464 26505329489 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (48:ℕ)=45+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 521838526464 26505329489 391378894848 19878997117 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (45:ℕ)=41+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 391378894848 19878997117 146767085568 7454623919 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (41:ℕ)=39+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 146767085568 7454623919 220150628352 11181935879 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 220150628352 11181935879 330225942528 16772903819 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=35+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 330225942528 16772903819 495338913792 25159355729 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 495338913792 25159355729 371504185344 18869516797 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 371504185344 18869516797 139314069504 7076068799 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 139314069504 7076068799 208971104256 10614103199 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 208971104256 10614103199 313456656384 15921154799 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 313456656384 15921154799 470184984576 23881732199 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 470184984576 23881732199 705277476864 35822598299 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 705277476864 35822598299 1057916215296 53733897449 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1057916215296 53733897449 793437161472 40300423087 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 793437161472 40300423087 1190155742208 60450634631 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1190155742208 60450634631 1785233613312 90675951947 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1785233613312 90675951947 2677850419968 136013927921 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 2677850419968 136013927921 2008387814976 102010445941 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 2008387814976 102010445941 188286357654 9563479307 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_6375652871 (n : ℕ) (hb : n%4=3) (hr : n%31381059609=6375652871) :
    ∃ q : ℕ, n=125524238436*q+6375652871 := by
  let k := n/31381059609
  have hk : n=31381059609*k+6375652871 := by
    calc
      n = n%31381059609+31381059609*(n/31381059609) := (Nat.mod_add_div n 31381059609).symm
      _ = 31381059609*k+6375652871 := by rw [hr, Nat.add_comm]
  have hh : (31381059609*k+6375652871)%4=3 := by rw [←hk]; exact hb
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
    n = 31381059609*k+6375652871 := hk
    _ = 31381059609*(4*q+0)+6375652871 := by rw [hq]
    _ = 125524238436*q+6375652871 := by ring

private theorem witness_6375652871 (n : ℕ) (hb : n%4=3) (hr : n%31381059609=6375652871) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[56]) m := by
  obtain ⟨q,hq⟩ := crt_6375652871 n hb hr
  refine ⟨103079215104*q+5235620639,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 103079215104 ≤ 125524238436)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_6375652871,replay_m_6375652871]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%31381059609=16836006074 ∨ n%31381059609=6375652871) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[56]) m := by
  rcases hr with h | h
  · exact witness_16836006074 n hb h
  · exact witness_6375652871 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163=47784884→n%31381059609∉[16836006074,6375652871]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 g hfail
  by_cases hx : n%129140163=47784884
  · by_cases hr : n%31381059609∈([16836006074,6375652871]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,56,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
