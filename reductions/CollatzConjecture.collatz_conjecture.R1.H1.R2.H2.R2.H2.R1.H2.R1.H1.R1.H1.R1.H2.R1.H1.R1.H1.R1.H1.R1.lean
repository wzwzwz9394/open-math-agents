import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Prospective reduction of CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

private theorem rUp797 (q : ℕ) :
    (collatzStep^[7]) (1119744*q+267611)=1889568*q+451595 := by
  rw [show (7:ℕ)=5+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1119744 267611 1679616 401417 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1679616 401417 1259712 301063 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 1 1259712 301063 1889568 451595 q (by decide) (by decide) (by decide) (by decide)

private theorem rLo797 (q : ℕ) :
    (collatzStep^[22]) (786432*q+187951)=1889568*q+451595 := by
  rw [show (22:ℕ)=20+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 786432 187951 1179648 281927 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1179648 281927 1769472 422891 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1769472 422891 2654208 634337 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2654208 634337 1990656 475753 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=10+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1990656 475753 1492992 356815 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1492992 356815 2239488 535223 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 2239488 535223 3359232 802835 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3359232 802835 5038848 1204253 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 5038848 1204253 1889568 451595 q (by decide) (by decide) (by decide) (by decide)

private theorem witness797 (n : ℕ) (h : n%1119744=267611) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/1119744
  have hn : n=1119744*q+267611 := by
    have hd := Nat.mod_add_div n 1119744
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 267611 (1119744*q))
  refine ⟨786432*q+187951,7,22,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,rUp797,rLo797]

private theorem rUp68 (q : ℕ) :
    (collatzStep^[7]) (1119744*q+640859)=1889568*q+1081451 := by
  rw [show (7:ℕ)=5+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1119744 640859 1679616 961289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=2+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1679616 961289 1259712 720967 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 1 1259712 720967 1889568 1081451 q (by decide) (by decide) (by decide) (by decide)

private theorem rLo68 (q : ℕ) :
    (collatzStep^[22]) (786432*q+450095)=1889568*q+1081451 := by
  rw [show (22:ℕ)=20+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 786432 450095 1179648 675143 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1179648 675143 1769472 1012715 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1769472 1012715 2654208 1519073 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 2654208 1519073 1990656 1139305 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=10+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 1990656 1139305 1492992 854479 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 1492992 854479 2239488 1281719 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 2239488 1281719 3359232 1922579 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3359232 1922579 5038848 2883869 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 5038848 2883869 1889568 1081451 q (by decide) (by decide) (by decide) (by decide)

private theorem witness68 (n : ℕ) (h : n%1119744=640859) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  let q := n/1119744
  have hn : n=1119744*q+640859 := by
    have hd := Nat.mod_add_div n 1119744
    rw [h] at hd
    exact hd.symm.trans (Nat.add_comm 640859 (1119744*q))
  refine ⟨786432*q+450095,7,22,by omega,?_,?_,?_⟩
  · rw [hn]
    omega
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hn,rUp68,rLo68]

private theorem cellWitness (n : ℕ) (h512 : n%512=347)
    (h2187 : n%2187∈([797,68]:List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3≠0 ∧
      (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h2187
  rcases h2187 with h|h
  · apply witness797 n
    have hm : n ≡ 267611 [MOD 512*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 2187)).mp
        ⟨by simpa [Nat.ModEq] using h512, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm
  · apply witness68 n
    have hm : n ≡ 640859 [MOD 512*2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 2187)).mp
        ⟨by simpa [Nat.ModEq] using h512, by simpa [Nat.ModEq] using h⟩
    simpa [Nat.ModEq] using hm

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=5→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%243≠167→n%1594323≠542705→n%1594323∉[49820,1112702]→n%3486784401∉[290565365,2615088299]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H3 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=23→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%124416∉[69467,110939]→n%147456∉[32603]→n%294912∉[41819,272219]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn h0 ha hb hc hd hres hcy h31 h49 g hfail
  have hbit : n%512=347 :=
    (Nat.mod_mod_of_dvd n (by decide : 512 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  have h9 : n%9=5 :=
    (Nat.mod_mod_of_dvd n (by decide : 9 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  have h27mod : (n%27)%9=5 := (Nat.mod_mod_of_dvd n (by decide : 9 ∣ 27)).trans h9
  have h27bound : n%27<27 := Nat.mod_lt n (by decide)
  have hsplit : n%27=14 ∨ n%27=5 ∨ n%27=23 := by omega
  rcases hsplit with hx|hx|hx
  · by_cases hy : n%2187∈([797,68]:List ℕ)
    · exact Or.inr (cellWitness n hbit hy)
    · exact h1 n hn h0 hx ha hc hd hy hfail
  · exact h2 n hn h0 hx ha hc hd hres hcy h31 h49 hfail
  · exact h3 n hn h0 hx ha hb hc hd hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
