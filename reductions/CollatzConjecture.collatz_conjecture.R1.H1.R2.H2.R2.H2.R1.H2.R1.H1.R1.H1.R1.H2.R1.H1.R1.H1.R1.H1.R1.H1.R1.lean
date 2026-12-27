import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Prospective follow-up to #381990, contingent on parent registration.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private theorem replay_n_266369 (q : ℕ) :
    (collatzStep^[2]) (6377292*q+3455015) = 9565938*q+5182523 := by
  exact affineEdge 1 6377292 3455015 9565938 5182523 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_266369 (q : ℕ) :
    (collatzStep^[33]) (6291456*q+3408511) = 9565938*q+5182523 := by
  rw [show (33:ℕ)=31+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6291456 3408511 9437184 5112767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9437184 5112767 14155776 7669151 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14155776 7669151 21233664 11503727 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21233664 11503727 31850496 17255591 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 31850496 17255591 47775744 25883387 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 47775744 25883387 71663616 38825081 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 71663616 38825081 53747712 29118811 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 53747712 29118811 80621568 43678217 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 80621568 43678217 60466176 32758663 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 60466176 32758663 90699264 49137995 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 90699264 49137995 136048896 73706993 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 136048896 73706993 102036672 55280245 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 102036672 55280245 9565938 5182523 q (by decide) (by decide) (by decide) (by decide)

private theorem fourCases (a : ℕ) (h : a < 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

private theorem crt_266369 (n : ℕ) (hb : n%4=3) (hr : n%1594323=266369) :
    ∃ q : ℕ, n=6377292*q+3455015 := by
  let k := n/1594323
  have hk : n=1594323*k+266369 := by
    calc
      n = n%1594323+1594323*(n/1594323) := (Nat.mod_add_div n 1594323).symm
      _ = 1594323*k+266369 := by rw [hr, Nat.add_comm]
  have hh : (1594323*k+266369)%4=3 := by rw [←hk]; exact hb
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
    n = 1594323*k+266369 := hk
    _ = 1594323*(4*q+2)+266369 := by rw [hq]
    _ = 6377292*q+3455015 := by ring

private theorem witness_266369 (n : ℕ) (hb : n%4=3) (hr : n%1594323=266369) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[33]) m := by
  obtain ⟨q,hq⟩ := crt_266369 n hb hr
  refine ⟨6291456*q+3408511,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 6291456 ≤ 6377292)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_266369,replay_m_266369]

private theorem replay_n_1329251 (q : ℕ) :
    (collatzStep^[2]) (6377292*q+1329251) = 9565938*q+1993877 := by
  exact affineEdge 1 6377292 1329251 9565938 1993877 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_1329251 (q : ℕ) :
    (collatzStep^[33]) (6291456*q+1311359) = 9565938*q+1993877 := by
  rw [show (33:ℕ)=31+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6291456 1311359 9437184 1967039 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9437184 1967039 14155776 2950559 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14155776 2950559 21233664 4425839 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21233664 4425839 31850496 6638759 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 31850496 6638759 47775744 9958139 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 47775744 9958139 71663616 14937209 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 71663616 14937209 53747712 11202907 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 53747712 11202907 80621568 16804361 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 80621568 16804361 60466176 12603271 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 60466176 12603271 90699264 18904907 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 90699264 18904907 136048896 28357361 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 136048896 28357361 102036672 21268021 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 102036672 21268021 9565938 1993877 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_1329251 (n : ℕ) (hb : n%4=3) (hr : n%1594323=1329251) :
    ∃ q : ℕ, n=6377292*q+1329251 := by
  let k := n/1594323
  have hk : n=1594323*k+1329251 := by
    calc
      n = n%1594323+1594323*(n/1594323) := (Nat.mod_add_div n 1594323).symm
      _ = 1594323*k+1329251 := by rw [hr, Nat.add_comm]
  have hh : (1594323*k+1329251)%4=3 := by rw [←hk]; exact hb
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
    n = 1594323*k+1329251 := hk
    _ = 1594323*(4*q+0)+1329251 := by rw [hq]
    _ = 6377292*q+1329251 := by ring

private theorem witness_1329251 (n : ℕ) (hb : n%4=3) (hr : n%1594323=1329251) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[33]) m := by
  obtain ⟨q,hq⟩ := crt_1329251 n hb hr
  refine ⟨6291456*q+1311359,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 6291456 ≤ 6377292)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_1329251,replay_m_1329251]

private theorem high_bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%1594323=266369 ∨ n%1594323=1329251) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[33]) m := by
  rcases hr with h | h
  · exact witness_266369 n hb h
  · exact witness_1329251 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd g hfail
  by_cases hx : n%243=41
  · by_cases hr : n%1594323∈([266369,1329251]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := high_bridge_witness n h4 hr
      exact Or.inr ⟨m,2,33,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
