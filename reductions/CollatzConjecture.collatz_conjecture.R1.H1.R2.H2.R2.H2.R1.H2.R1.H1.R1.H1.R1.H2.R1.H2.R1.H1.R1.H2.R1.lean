import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Prospective one-file reduction, subject to parent registration and compiler check.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

private theorem replay_n_45248 (q : ℕ) :
    (collatzStep^[7]) (944784*q+222395) = 1594323*q+375293 := by
  rw [show (7:ℕ)=5+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 944784 222395 1417176 333593 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1417176 333593 1062882 250195 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 1 1062882 250195 1594323 375293 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_45248 (q : ℕ) :
    (collatzStep^[30]) (786432*q+185119) = 1594323*q+375293 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 786432 185119 1179648 277679 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1179648 277679 1769472 416519 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1769472 416519 2654208 624779 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2654208 624779 3981312 937169 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=19+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3981312 937169 2985984 702877 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=15+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 2985984 702877 1119744 263579 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1119744 263579 1679616 395369 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=10+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1679616 395369 1259712 296527 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1259712 296527 1889568 444791 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1889568 444791 2834352 667187 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2834352 667187 4251528 1000781 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4251528 1000781 1594323 375293 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_45248 (n : ℕ) (h16 : n%16=11)
    (hr : n%59049=45248) : ∃ q : ℕ, n=944784*q+222395 := by
  let k := n/59049
  have hk : n=59049*k+45248 := by omega
  have h9 : (9*n)%16=3 := by
    rw [Nat.mul_mod,h16]
  have hmul : 9*n=16*(33215*k+25452)+(k+0) := by omega
  rw [hmul,Nat.add_mod,Nat.mul_mod] at h9
  have hkmod : k%16=3 := by simpa using h9
  refine ⟨k/16,?_⟩
  omega

private theorem witness_45248 (n : ℕ) (h16 : n%16=11)
    (hr : n%59049=45248) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  obtain ⟨q,hq⟩ := crt_45248 n h16 hr
  refine ⟨786432*q+185119,7,30,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_45248,replay_m_45248]

private theorem replay_n_5882 (q : ℕ) :
    (collatzStep^[7]) (944784*q+537323) = 1594323*q+906734 := by
  rw [show (7:ℕ)=5+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 944784 537323 1417176 805985 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1417176 805985 1062882 604489 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 1 1062882 604489 1594323 906734 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_5882 (q : ℕ) :
    (collatzStep^[30]) (786432*q+447263) = 1594323*q+906734 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 786432 447263 1179648 670895 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1179648 670895 1769472 1006343 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1769472 1006343 2654208 1509515 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2654208 1509515 3981312 2264273 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=19+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3981312 2264273 2985984 1698205 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=15+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 2985984 1698205 1119744 636827 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1119744 636827 1679616 955241 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=10+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1679616 955241 1259712 716431 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1259712 716431 1889568 1074647 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1889568 1074647 2834352 1611971 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2834352 1611971 4251528 2417957 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 3 4251528 2417957 1594323 906734 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_5882 (n : ℕ) (h16 : n%16=11)
    (hr : n%59049=5882) : ∃ q : ℕ, n=944784*q+537323 := by
  let k := n/59049
  have hk : n=59049*k+5882 := by omega
  have h9 : (9*n)%16=3 := by
    rw [Nat.mul_mod,h16]
  have hmul : 9*n=16*(33215*k+3308)+(k+10) := by omega
  rw [hmul,Nat.add_mod,Nat.mul_mod] at h9
  have hsmall : (k+10)%16=3 := by simpa using h9
  rw [Nat.add_mod] at hsmall
  norm_num at hsmall
  have hkmod : k%16=9 := by omega
  refine ⟨k/16,?_⟩
  omega

private theorem witness_5882 (n : ℕ) (h16 : n%16=11)
    (hr : n%59049=5882) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  obtain ⟨q,hq⟩ := crt_5882 n h16 hr
  refine ⟨786432*q+447263,7,30,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_5882,replay_m_5882]


private theorem new_witness (n : ℕ) (h16 : n%16=11)
    (hr : n%59049∈([45248,5882]:List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h | h
  · exact witness_45248 n h16 h
  · exact witness_5882 n h16 h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1787→n%73728∉[1787,20219,29435,34043,38651,43259,57083,70907]→n%124416∉[61691,103163]→n%147456∉[98555,121595]→n%294912∉[89339,135419,213755]→n%243≠167→n%1594323≠542705→n%6561∉[4370,6557]→n%243=50→n%59049∉[45248,5882]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1787→n%73728∉[1787,20219,29435,34043,38651,43259,57083,70907]→n%124416∉[61691,103163]→n%147456∉[98555,121595]→n%294912∉[89339,135419,213755]→n%243≠167→n%1594323≠542705→n%6561∉[4370,6557]→n%243≠50→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 ha hb hc hd hres hcy hcompact g hfail
  by_cases h50 : n%243=50
  · by_cases he : n%59049∈([45248,5882]:List ℕ)
    · have h16 : n%16=11 := (Nat.mod_mod_of_dvd n (by decide : 16 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      exact Or.inr (new_witness n h16 he)
    · exact h1 n hn h0 ha hb hc hd hres hcy hcompact h50 he hfail
  · exact h2 n hn h0 ha hb hc hd hres hcy hcompact h50 hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
