import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Prospective reduction of CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
open CollatzConjecture

private theorem half_double (a : ℕ) : collatzStep (2*a)=a := by
  simp [collatzStep]

private theorem halves (e a : ℕ) : (collatzStep^[e]) (2^e*a)=a := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_add_apply,Function.iterate_one]
    have hbase : 2^(e+1)*a=2*(2^e*a) := by rw [pow_succ]; ring
    rw [hbase,half_double,ih]

private theorem rowEdge (e a b c d q : ℕ)
    (ha : a%2=0) (hb : b%2=1)
    (h1 : 3*a=2^e*c) (h2 : 3*b+1=2^e*d) :
    (collatzStep^[e+1]) (a*q+b)=c*q+d := by
  have hp : (a*q+b)%2=1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hb]
    simp
  have hno : ¬ Even (a*q+b) := fun h => by
    have h' := Nat.even_iff.mp h
    omega
  have heq : 3*(a*q+b)+1=2^e*(c*q+d) := by
    calc
      3*(a*q+b)+1=(3*a)*q+(3*b+1) := by ring
      _=2^e*c*q+2^e*d := by rw [h1,h2]
      _=2^e*(c*q+d) := by ring
  rw [Function.iterate_add_apply,Function.iterate_one,collatzStep,if_neg hno,
    heq,halves]

private theorem upper0 (q : ℕ) :
    (collatzStep^[9]) (139968*q+87719)=354294*q+222041 := by
  rw [show (9:ℕ)=7+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 139968 87719 209952 131579 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 209952 131579 314928 197369 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 314928 197369 236196 148027 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 1 236196 148027 354294 222041 q (by decide) (by decide) (by decide) (by decide)

private theorem lower0 (q : ℕ) :
    (collatzStep^[24]) (98304*q+61607)=354294*q+222041 := by
  rw [show (24:ℕ)=22+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 98304 61607 147456 92411 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 147456 92411 221184 138617 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=17+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 221184 138617 165888 103963 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 165888 103963 248832 155945 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=12+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 248832 155945 186624 116959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 186624 116959 279936 175439 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 279936 175439 419904 263159 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 419904 263159 629856 394739 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 629856 394739 944784 592109 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 944784 592109 354294 222041 q (by decide) (by decide) (by decide) (by decide)

private theorem witness0 (n : ℕ) (h : n%139968=87719) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/139968
  have hn : n=139968*q+87719 := by
    have hd := Nat.mod_add_div n 139968
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 87719 (139968*q))
  refine ⟨98304*q+61607,9,24,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,upper0,lower0]

private theorem upper1 (q : ℕ) :
    (collatzStep^[9]) (139968*q+134375)=354294*q+340139 := by
  rw [show (9:ℕ)=7+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 139968 134375 209952 201563 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 209952 201563 314928 302345 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 314928 302345 236196 226759 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 1 236196 226759 354294 340139 q (by decide) (by decide) (by decide) (by decide)

private theorem lower1 (q : ℕ) :
    (collatzStep^[24]) (98304*q+94375)=354294*q+340139 := by
  rw [show (24:ℕ)=22+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 98304 94375 147456 141563 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 147456 141563 221184 212345 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=17+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 221184 212345 165888 159259 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 165888 159259 248832 238889 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=12+(2+1) by decide, Function.iterate_add_apply,rowEdge 2 248832 238889 186624 179167 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 186624 179167 279936 268751 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 279936 268751 419904 403127 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 419904 403127 629856 604691 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide, Function.iterate_add_apply,rowEdge 1 629856 604691 944784 907037 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 944784 907037 354294 340139 q (by decide) (by decide) (by decide) (by decide)

private theorem witness1 (n : ℕ) (h : n%139968=134375) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/139968
  have hn : n=139968*q+134375 := by
    have hd := Nat.mod_add_div n 139968
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 134375 (139968*q))
  refine ⟨98304*q+94375,9,24,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,upper1,lower1]

private theorem cellWitness (n : ℕ) (h64 : n%64=39) (h2187 : n%2187∈([239,968]:List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h2187
  rcases h2187 with h|h
  · apply witness0 n
    have hm : n ≡ 87719 [MOD 64*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 2187)).mp
        ⟨by simpa [Nat.ModEq] using h64, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm
  · apply witness1 n
    have hm : n ≡ 134375 [MOD 64*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 2187)).mp
        ⟨by simpa [Nat.ModEq] using h64, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm

private theorem trimGuard (n M : ℕ) (big small : List ℕ)
    (hb : n%M∉big) (he : small=big.filter (fun v => decide (v%4608∈([167,347,743,1607]:List ℕ)))) : n%M∉small := by
  intro hs
  rw [he] at hs
  exact hb (List.mem_filter.mp hs).1

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[167,347,743,1607]→n%73728∉[347,1607,4955,6215,9383,9563,10823,13991,14171,14567,15431,18779,20039,23387,23783,27995,29255,32423,32999,37211,38471,41639,46427,47687,50855,52295,55643,56903,60251,64859,65255,66119,69287,69863,70727]→n%124416∉[10823,18599,23783,65255,69467,93767,101543,110939]→n%147456∉[24647,32603,42215,133799]→n%294912∉[78503,9959,248999,249575,33863,185063,41819,264263,193703,272219,198887,129191,134375]→n%243≠167→n%1594323≠542705→n%64≠39→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[167,347,743,1607]→n%73728∉[347,1607,4955,6215,9383,9563,10823,13991,14171,14567,15431,18779,20039,23387,23783,27995,29255,32423,32999,37211,38471,41639,46427,47687,50855,52295,55643,56903,60251,64859,65255,66119,69287,69863,70727]→n%124416∉[10823,18599,23783,65255,69467,93767,101543,110939]→n%147456∉[24647,32603,42215,133799]→n%294912∉[78503,9959,248999,249575,33863,185063,41819,264263,193703,272219,198887,129191,134375]→n%243≠167→n%1594323≠542705→n%64=39→n%2187∉[239,968]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 ha hb hc hd hres hcy g hfail
  by_cases hx : n%64=39
  · by_cases hy : n%2187∈([239,968]:List ℕ)
    · exact Or.inr (cellWitness n hx hy)
    · exact h2 n hn h0 (trimGuard n 73728 _ _ ha (by decide))
        (trimGuard n 124416 _ _ hb (by decide)) (trimGuard n 147456 _ _ hc (by decide))
        (trimGuard n 294912 _ _ hd (by decide)) hres hcy hx hy hfail
  · exact h1 n hn h0 (trimGuard n 73728 _ _ ha (by decide))
      (trimGuard n 124416 _ _ hb (by decide)) (trimGuard n 147456 _ _ hc (by decide))
      (trimGuard n 294912 _ _ hd (by decide)) hres hcy hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
