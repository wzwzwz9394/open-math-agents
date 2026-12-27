import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Prospective reduction of CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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

private theorem replay_n_4370 (q : ℕ) :
    (collatzStep^[10]) (839808*q+483323) = 1062882*q+611707 := by
  rw [show (10:ℕ)=8+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 839808 483323 1259712 724985 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=5+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1259712 724985 944784 543739 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=3+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 944784 543739 1417176 815609 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 1417176 815609 1062882 611707 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_4370 (q : ℕ) :
    (collatzStep^[28]) (786432*q+452603) = 1062882*q+611707 := by
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 786432 452603 1179648 678905 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=23+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1179648 678905 884736 509179 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 884736 509179 1327104 763769 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1327104 763769 995328 572827 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 995328 572827 1492992 859241 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1492992 859241 1119744 644431 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1119744 644431 1679616 966647 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1679616 966647 2519424 1449971 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2519424 1449971 3779136 2174957 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=3+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3779136 2174957 1417176 815609 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 1417176 815609 1062882 611707 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_4370 (n : ℕ) (h128 : n%128=123)
    (h6561 : n%6561=4370) : ∃ q : ℕ, n=839808*q+483323 := by
  let k := n/6561
  have hk : n=6561*k+4370 := by omega
  have h97 : (97*n)%128=27 := by
    rw [Nat.mul_mod,h128]
  have hmul : 97*n=128*(4972*k+3311)+(k+82) := by omega
  rw [hmul,Nat.add_mod,Nat.mul_mod] at h97
  have hsmall : (k+82)%128=27 := by simpa using h97
  rw [Nat.add_mod] at hsmall
  norm_num at hsmall
  have hr : k%128=73 := by omega
  refine ⟨k/128,?_⟩
  omega

private theorem witness_4370 (n : ℕ) (h128 : n%128=123)
    (h6561 : n%6561=4370) :
    let m := (2048*n-2743)/2187
    0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[10]) n = (collatzStep^[28]) m := by
  obtain ⟨q,hq⟩ := crt_4370 n h128 h6561
  dsimp only
  have hnum : 2048*n-2743=2187*(786432*q+452603) := by omega
  have hm : (2048*n-2743)/2187=786432*q+452603 := by
    rw [hnum]
    omega
  rw [hm]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_4370,replay_m_4370]

private theorem replay_n_6557 (q : ℕ) :
    (collatzStep^[10]) (839808*q+203387) = 1062882*q+257413 := by
  rw [show (10:ℕ)=8+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 839808 203387 1259712 305081 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (8:ℕ)=5+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1259712 305081 944784 228811 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=3+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 944784 228811 1417176 343217 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 1417176 343217 1062882 257413 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_6557 (q : ℕ) :
    (collatzStep^[28]) (786432*q+190459) = 1062882*q+257413 := by
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 786432 190459 1179648 285689 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=23+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1179648 285689 884736 214267 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 884736 214267 1327104 321401 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1327104 321401 995328 241051 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 995328 241051 1492992 361577 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1492992 361577 1119744 271183 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1119744 271183 1679616 406775 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1679616 406775 2519424 610163 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2519424 610163 3779136 915245 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=3+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3779136 915245 1417176 343217 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 1417176 343217 1062882 257413 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_6557 (n : ℕ) (h128 : n%128=123)
    (h6561 : n%6561=6557) : ∃ q : ℕ, n=839808*q+203387 := by
  let k := n/6561
  have hk : n=6561*k+6557 := by omega
  have h97 : (97*n)%128=27 := by
    rw [Nat.mul_mod,h128]
  have hmul : 97*n=128*(4972*k+4968)+(k+125) := by omega
  rw [hmul,Nat.add_mod,Nat.mul_mod] at h97
  have hsmall : (k+125)%128=27 := by simpa using h97
  rw [Nat.add_mod] at hsmall
  norm_num at hsmall
  have hr : k%128=30 := by omega
  refine ⟨k/128,?_⟩
  omega

private theorem witness_6557 (n : ℕ) (h128 : n%128=123)
    (h6561 : n%6561=6557) :
    let m := (2048*n-2743)/2187
    0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[10]) n = (collatzStep^[28]) m := by
  obtain ⟨q,hq⟩ := crt_6557 n h128 h6561
  dsimp only
  have hnum : 2048*n-2743=2187*(786432*q+190459) := by omega
  have hm : (2048*n-2743)/2187=786432*q+190459 := by
    rw [hnum]
    omega
  rw [hm]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_6557,replay_m_6557]

/-- For either congruence class the explicitly recovered smaller 3-unit
    witness meets the original trajectory at exactly the indicated raw times. -/
private theorem compact_witness (n : ℕ) (h128 : n%128=123)
    (hr : n%6561=4370 ∨ n%6561=6557) :
    let m := (2048*n-2743)/2187
    0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[10]) n = (collatzStep^[28]) m := by
  rcases hr with h | h
  · exact witness_4370 n h128 h
  · exact witness_6557 n h128 h

/-- This is the existential witness shape consumed by the public reduction. -/
private theorem compact_witness_exists (n : ℕ) (h128 : n%128=123)
    (hr : n%6561=4370 ∨ n%6561=6557) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  exact ⟨(2048*n-2743)/2187,10,28,compact_witness n h128 hr⟩

-- A residue guard may be shortened after splitting the underlying class.
private theorem trimGuard (n M r : ℕ) (big small : List ℕ)
    (hb : n%M∉big) (he : small=big.filter (fun v => decide (v%4608=r))) : n%M∉small := by
  intro hs
  rw [he] at hs
  exact hb (List.mem_filter.mp hs).1

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=2075→n%73728∉[2075,6683,15899,25115,34331,43547,52763,61979,71195]→n%124416∉[2075,85019]→n%294912∉[20507,260123,195611]→n%243≠167→n%1594323≠542705→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1787→n%73728∉[1787,20219,29435,34043,38651,43259,57083,70907]→n%124416∉[61691,103163]→n%147456∉[98555,121595]→n%294912∉[89339,135419,213755]→n%243≠167→n%1594323≠542705→n%6561∉[4370,6557]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 ha hb hc hd hres hcy h64 g hfail
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
  rcases h0 with hx | hx | hx | hx
  · have h128 : n%128=123 := (Nat.mod_mod_of_dvd n (by decide : 128 ∣ 4608)).symm.trans (by rw [hx] <;> decide)
    by_cases hy : n%6561∈([4370,6557]:List ℕ)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      exact Or.inr (compact_witness_exists n h128 hy)
    · exact h2 n hn hx (trimGuard n 73728 1787 _ _ ha (by decide))
        (trimGuard n 124416 1787 _ _ hb (by decide)) (trimGuard n 147456 1787 _ _ hc (by decide))
        (trimGuard n 294912 1787 _ _ hd (by decide)) hres hcy hy hfail
  · exact (h64 ((Nat.mod_mod_of_dvd n (by decide : 64 ∣ 4608)).symm.trans (by rw [hx] <;> decide))).elim
  · exact h1 n hn hx (trimGuard n 73728 2075 _ _ ha (by decide))
      (trimGuard n 124416 2075 _ _ hb (by decide))
      (trimGuard n 294912 2075 _ _ hd (by decide)) hres hcy hfail
  · exact (h64 ((Nat.mod_mod_of_dvd n (by decide : 64 ∣ 4608)).symm.trans (by rw [hx] <;> decide))).elim

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
