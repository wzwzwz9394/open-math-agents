import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Exact H2 descendant of #382254. Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

private theorem replay_n_132341 (q : ℕ) :
    (collatzStep^[2]) (2125764*q+1195223) = 3188646*q+1792835 := by
  exact affineEdge 1 2125764 1195223 3188646 1792835 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_132341 (q : ℕ) :
    (collatzStep^[30]) (1572864*q+884351) = 3188646*q+1792835 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1572864 884351 2359296 1326527 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2359296 1326527 3538944 1989791 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3538944 1989791 5308416 2984687 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5308416 2984687 7962624 4477031 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7962624 4477031 11943936 6715547 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 11943936 6715547 17915904 10073321 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 17915904 10073321 13436928 7554991 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 13436928 7554991 20155392 11332487 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 20155392 11332487 30233088 16998731 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 30233088 16998731 45349632 25498097 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 45349632 25498097 34012224 19123573 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 34012224 19123573 3188646 1792835 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_132341 (n : ℕ) (hb : n%4=3) (hr : n%531441=132341) :
    ∃ q : ℕ, n=2125764*q+1195223 := by
  let k := n/531441
  have hk : n=531441*k+132341 := by
    calc
      n = n%531441+531441*(n/531441) := (Nat.mod_add_div n 531441).symm
      _ = 531441*k+132341 := by rw [hr, Nat.add_comm]
  have hh : (531441*k+132341)%4=3 := by rw [←hk]; exact hb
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
    n = 531441*k+132341 := hk
    _ = 531441*(4*q+2)+132341 := by rw [hq]
    _ = 2125764*q+1195223 := by ring

private theorem witness_132341 (n : ℕ) (hb : n%4=3) (hr : n%531441=132341) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[30]) m := by
  obtain ⟨q,hq⟩ := crt_132341 n hb hr
  refine ⟨1572864*q+884351,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 1572864 ≤ 2125764)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_132341,replay_m_132341]

private theorem replay_n_309488 (q : ℕ) :
    (collatzStep^[2]) (2125764*q+1903811) = 3188646*q+2855717 := by
  exact affineEdge 1 2125764 1903811 3188646 2855717 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_309488 (q : ℕ) :
    (collatzStep^[30]) (1572864*q+1408639) = 3188646*q+2855717 := by
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1572864 1408639 2359296 2112959 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2359296 2112959 3538944 3169439 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3538944 3169439 5308416 4754159 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5308416 4754159 7962624 7131239 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7962624 7131239 11943936 10696859 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 11943936 10696859 17915904 16045289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 17915904 16045289 13436928 12033967 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 13436928 12033967 20155392 18050951 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 20155392 18050951 30233088 27076427 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 30233088 27076427 45349632 40614641 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 45349632 40614641 34012224 30460981 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 34012224 30460981 3188646 2855717 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_309488 (n : ℕ) (hb : n%4=3) (hr : n%531441=309488) :
    ∃ q : ℕ, n=2125764*q+1903811 := by
  let k := n/531441
  have hk : n=531441*k+309488 := by
    calc
      n = n%531441+531441*(n/531441) := (Nat.mod_add_div n 531441).symm
      _ = 531441*k+309488 := by rw [hr, Nat.add_comm]
  have hh : (531441*k+309488)%4=3 := by rw [←hk]; exact hb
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
    n = 531441*k+309488 := hk
    _ = 531441*(4*q+3)+309488 := by rw [hq]
    _ = 2125764*q+1903811 := by ring

private theorem witness_309488 (n : ℕ) (hb : n%4=3) (hr : n%531441=309488) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[30]) m := by
  obtain ⟨q,hq⟩ := crt_309488 n hb hr
  refine ⟨1572864*q+1408639,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 1572864 ≤ 2125764)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_309488,replay_m_309488]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%531441=132341 ∨ n%531441=309488) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[30]) m := by
  rcases hr with h | h
  · exact witness_132341 n hb h
  · exact witness_309488 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243≠149→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 g hfail
  by_cases hx : n%243=149
  · by_cases hr : n%531441∈([132341,309488]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,30,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
