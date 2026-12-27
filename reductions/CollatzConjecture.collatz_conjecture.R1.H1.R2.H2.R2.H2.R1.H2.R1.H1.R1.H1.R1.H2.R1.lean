import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @TheBeems
-- Direct inverse word proves the residue n mod 1594323 = 542705.

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

private theorem cylinderReplay (q : ℕ) :
    (collatzStep^[31]) (3145728*q+535399)=3188646*q+542705 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 3145728 535399 4718592 803099 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 4718592 803099 7077888 1204649 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=24+(2+1) by decide,
    Function.iterate_add_apply,rowEdge 2 7077888 1204649 5308416 903487 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 5308416 903487 7962624 1355231 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 7962624 1355231 11943936 2032847 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 11943936 2032847 17915904 3049271 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 17915904 3049271 26873856 4573907 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 26873856 4573907 40310784 6860861 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=10+(3+1) by decide,
    Function.iterate_add_apply,rowEdge 3 40310784 6860861 15116544 2572823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 15116544 2572823 22674816 3859235 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,
    Function.iterate_add_apply,rowEdge 1 22674816 3859235 34012224 5788853 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 5 34012224 5788853 3188646 542705 q (by decide) (by decide) (by decide) (by decide)

private theorem cylinderWitness (n : ℕ) (hn : n%1594323=542705) (hodd : n%2=1) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  let k := n/1594323
  have hkeq : n=1594323*k+542705 := by
    have hd := Nat.mod_add_div n 1594323
    rw [hn] at hd
    exact hd.symm.trans (Nat.add_comm 542705 (1594323*k))
  have hpar : (1594323*k+542705)%2=1 := by
    rw [← hkeq]
    exact hodd
  have hk : k%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact h
    · rw [Nat.add_mod,Nat.mul_mod,h] at hpar
      norm_num at hpar
  let q := k/2
  have hkq : k=2*q := by
    have hd := Nat.mod_add_div k 2
    rw [hk,zero_add] at hd
    exact hd.symm
  have heq : n=3188646*q+542705 := by
    rw [hkeq,hkq]
    ring
  refine ⟨3145728*q+535399,0,31,?_,?_,?_,?_⟩
  · exact Nat.add_pos_right _ (by decide)
  · rw [heq]
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right q (by decide : 3145728 ≤ 3188646))
      (by decide : 535399 < 542705)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · simp only [Function.iterate_zero,id_eq]
    rw [cylinderReplay,← heq]

private theorem base_guard_odd (n : ℕ) (h :
    n%4608∈([167,347,743,1607,1787,1895,2075,2471]:List ℕ)) : n%2=1 := by
  have he : (n%4608)%2=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  exact (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4608)).symm.trans he

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[167,347,743,1607]→n%73728∉[6143,347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]→n%124416∉[2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]→n%147456∉[74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]→n%294912∉[73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]→n%243≠167→n%1594323≠542705→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[1787,1895,2075,2471]→n%73728∉[6143,347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]→n%124416∉[2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]→n%147456∉[74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]→n%294912∉[73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]→n%243≠167→n%1594323≠542705→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 ha hb hc hd hres g hfail
  have hodd : n%2=1 := base_guard_odd n h0
  by_cases hcy : n%1594323=542705
  · exact Or.inr (cylinderWitness n hcy hodd)
  · have hcases : n%4608∈([167,347,743,1607]:List ℕ) ∨
        n%4608∈([1787,1895,2075,2471]:List ℕ) := by
      change n%4608∈(([167,347,743,1607]++[1787,1895,2075,2471]):List ℕ) at h0
      exact List.mem_append.mp h0
    rcases hcases with h | h
    · exact h1 n hn h ha hb hc hd hres hcy hfail
    · exact h2 n hn h ha hb hc hd hres hcy hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
