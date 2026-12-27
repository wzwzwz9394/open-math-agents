import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Prospective reduction of CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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


private theorem rLo500 (q : ℕ) :
    (collatzStep^[23]) (98304*q+49567)=118098*q+59549 := by
  rw [show (23:ℕ)=21+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 98304 49567 147456 74351 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 147456 74351 221184 111527 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 221184 111527 331776 167291 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 331776 167291 497664 250937 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=12+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 497664 250937 373248 188203 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 373248 188203 559872 282305 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=7+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 559872 282305 419904 211729 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 419904 211729 314928 158797 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 314928 158797 118098 59549 q (by decide) (by decide) (by decide) (by decide)

private theorem witness500 (n : ℕ) (h : n%118098=59549) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/118098
  have hn : n=118098*q+59549 := by
    have hd := Nat.mod_add_div n 118098
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 59549 (118098*q))
  refine ⟨98304*q+49567,0,23,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · simpa [hn] using (rLo500 q).symm


private theorem rLo20183 (q : ℕ) :
    (collatzStep^[23]) (98304*q+16799)=118098*q+20183 := by
  rw [show (23:ℕ)=21+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 98304 16799 147456 25199 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 147456 25199 221184 37799 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 221184 37799 331776 56699 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 331776 56699 497664 85049 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=12+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 497664 85049 373248 63787 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 373248 63787 559872 95681 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=7+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 559872 95681 419904 71761 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 419904 71761 314928 53821 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 314928 53821 118098 20183 q (by decide) (by decide) (by decide) (by decide)

private theorem witness20183 (n : ℕ) (h : n%118098=20183) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/118098
  have hn : n=118098*q+20183 := by
    have hd := Nat.mod_add_div n 118098
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 20183 (118098*q))
  refine ⟨98304*q+16799,0,23,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · simpa [hn] using (rLo20183 q).symm

private theorem cellWitness (n : ℕ) (h2 : n%2=1)
    (h59049 : n%59049∈([500,20183]:List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h59049
  rcases h59049 with h|h
  · apply witness500 n
    have hm : n ≡ 59549 [MOD 2*59049] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 59049)).mp
        ⟨by simpa [Nat.ModEq] using h2, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm
  · apply witness20183 n
    have hm : n ≡ 20183 [MOD 2*59049] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 59049)).mp
        ⟨by simpa [Nat.ModEq] using h2, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm


private theorem rUpcommon797 (q : ℕ) :
    (collatzStep^[10]) (1119744*q+416327)=1417176*q+526915 := by
  rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1119744 416327 1679616 624491 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1679616 624491 2519424 936737 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=3+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2519424 936737 1889568 702553 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 2 1889568 702553 1417176 526915 q (by decide) (by decide) (by decide) (by decide)

private theorem rLocommon797 (q : ℕ) :
    (collatzStep^[25]) (786432*q+292399)=1417176*q+526915 := by
  rw [show (25:ℕ)=23+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 786432 292399 1179648 438599 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1179648 438599 1769472 657899 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1769472 657899 2654208 986849 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=16+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2654208 986849 1990656 740137 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1990656 740137 1492992 555103 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1492992 555103 2239488 832655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 2239488 832655 3359232 1248983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3359232 1248983 5038848 1873475 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 5038848 1873475 7558272 2810213 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 4 7558272 2810213 1417176 526915 q (by decide) (by decide) (by decide) (by decide)

private theorem witnesscommon797 (n : ℕ) (h : n%1119744=416327) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/1119744
  have hn : n=1119744*q+416327 := by
    have hd := Nat.mod_add_div n 1119744
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 416327 (1119744*q))
  refine ⟨786432*q+292399,10,25,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,rUpcommon797,rLocommon797]

private theorem rUpcommon68 (q : ℕ) :
    (collatzStep^[10]) (1119744*q+789575)=1417176*q+999307 := by
  rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1119744 789575 1679616 1184363 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1679616 1184363 2519424 1776545 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=3+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2519424 1776545 1889568 1332409 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 2 1889568 1332409 1417176 999307 q (by decide) (by decide) (by decide) (by decide)

private theorem rLocommon68 (q : ℕ) :
    (collatzStep^[25]) (786432*q+554543)=1417176*q+999307 := by
  rw [show (25:ℕ)=23+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 786432 554543 1179648 831815 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1179648 831815 1769472 1247723 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1769472 1247723 2654208 1871585 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=16+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2654208 1871585 1990656 1403689 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1990656 1403689 1492992 1052767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1492992 1052767 2239488 1579151 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 2239488 1579151 3359232 2368727 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3359232 2368727 5038848 3553091 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 5038848 3553091 7558272 5329637 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 4 7558272 5329637 1417176 999307 q (by decide) (by decide) (by decide) (by decide)

private theorem witnesscommon68 (n : ℕ) (h : n%1119744=789575) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/1119744
  have hn : n=1119744*q+789575 := by
    have hd := Nat.mod_add_div n 1119744
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 789575 (1119744*q))
  refine ⟨786432*q+554543,10,25,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,rUpcommon68,rLocommon68]

private theorem commonWitness (n : ℕ) (h512 : n%512=71)
    (h2187 : n%2187∈([797,68]:List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h2187
  rcases h2187 with h|h
  · apply witnesscommon797 n
    have hm : n ≡ 416327 [MOD 512*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 2187)).mp
        ⟨by simpa [Nat.ModEq] using h512, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm
  · apply witnesscommon68 n
    have hm : n ≡ 789575 [MOD 512*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 2187)).mp
        ⟨by simpa [Nat.ModEq] using h512, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1607→n%27=14→n%73728∉[1607,6215,10823,15431,20039,29255,38471,47687,52295,56903,66119,70727]→n%147456∉[24647]→n%294912∉[33863,264263]→n%2187∉[797,68]→n%59049∉[500,20183]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1607→n%27=5→n%73728∉[1607,6215,10823,15431,20039,29255,38471,47687,52295,56903,66119,70727]→n%147456∉[24647]→n%294912∉[33863,264263]→n%243≠167→n%1594323≠542705→n%1594323∉[49820,1112702]→n%3486784401∉[290565365,2615088299]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H3 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1607→n%27=23→n%73728∉[1607,6215,10823,15431,20039,29255,38471,47687,52295,56903,66119,70727]→n%124416∉[10823,93767]→n%147456∉[24647]→n%294912∉[33863,264263]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn h0 ha hb hc hd hres hcy h31 h49 g hfail
  have hbit : n%2=1 :=
    (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  have h512 : n%512=71 :=
    (Nat.mod_mod_of_dvd n (by decide : 512 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  have h9 : n%9=5 :=
    (Nat.mod_mod_of_dvd n (by decide : 9 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  have h27mod : (n%27)%9=5 := (Nat.mod_mod_of_dvd n (by decide : 9 ∣ 27)).trans h9
  have h27bound : n%27<27 := Nat.mod_lt n (by decide)
  have hsplit : n%27=14 ∨ n%27=5 ∨ n%27=23 := by omega
  rcases hsplit with hx|hx|hx
  · by_cases hyCommon : n%2187∈([797,68]:List ℕ)
    · exact Or.inr (commonWitness n h512 hyCommon)
    by_cases hy : n%59049∈([500,20183]:List ℕ)
    · exact Or.inr (cellWitness n hbit hy)
    · exact h1 n hn h0 hx ha hc hd hyCommon hy hfail
  · exact h2 n hn h0 hx ha hc hd hres hcy h31 h49 hfail
  · exact h3 n hn h0 hx ha hb hc hd hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
