import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Prospective reduction of CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

private theorem replay_49820 (q : ℕ) :
    (collatzStep^[31]) (3145728*q+1622011) = 3188646*q+1644143 := by
  rw [show (31:ℕ)=29+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3145728 1622011 4718592 2433017 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=26+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 4718592 2433017 3538944 1824763 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3538944 1824763 5308416 2737145 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=21+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 5308416 2737145 3981312 2052859 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3981312 2052859 5971968 3079289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=16+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 5971968 3079289 4478976 2309467 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 4478976 2309467 6718464 3464201 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=11+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 6718464 3464201 5038848 2598151 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 5038848 2598151 7558272 3897227 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 7558272 3897227 11337408 5845841 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 11337408 5845841 8503056 4384381 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 8503056 4384381 3188646 1644143 q (by decide) (by decide) (by decide) (by decide)

private theorem witness_49820 (n : ℕ) (hodd : n%2=1) (hmod : n%1594323=49820) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[31]) m = n := by
  let t := n/1594323
  have ht : n=1594323*t+49820 := by
    have h := Nat.mod_add_div n 1594323
    rw [hmod] at h
    exact h.symm.trans (Nat.add_comm _ _)
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · have hp := congrArg (fun u : ℕ => u%2) ht
    rw [hodd, Nat.add_mod, Nat.mul_mod, ht0] at hp
    norm_num at hp
  · let q := t/2
    have hq := Nat.mod_add_div t 2
    rw [ht1] at hq
    have heq : t=2*q + 1 := by exact hq.symm.trans (Nat.add_comm _ _)
    have hn : n=3188646*q+1644143 := by
      calc
        n = _ := ht
        _ = _ := by rw [heq]; ring
    refine ⟨3145728*q+1622011, Nat.add_pos_right _ (by decide), ?_, ?_, ?_⟩
    · rw [hn]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide)) (by decide)
    · rw [Nat.add_mod,Nat.mul_mod]
      norm_num
    · exact (replay_49820 q).trans hn.symm

private theorem replay_1112702 (q : ℕ) :
    (collatzStep^[31]) (3145728*q+2670587) = 3188646*q+2707025 := by
  rw [show (31:ℕ)=29+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3145728 2670587 4718592 4005881 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=26+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 4718592 4005881 3538944 3004411 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3538944 3004411 5308416 4506617 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=21+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 5308416 4506617 3981312 3379963 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 3981312 3379963 5971968 5069945 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=16+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 5971968 5069945 4478976 3802459 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 4478976 3802459 6718464 5703689 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=11+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 6718464 5703689 5038848 4277767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 5038848 4277767 7558272 6416651 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 7558272 6416651 11337408 9624977 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 11337408 9624977 8503056 7218733 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 8503056 7218733 3188646 2707025 q (by decide) (by decide) (by decide) (by decide)

private theorem witness_1112702 (n : ℕ) (hodd : n%2=1) (hmod : n%1594323=1112702) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[31]) m = n := by
  let t := n/1594323
  have ht : n=1594323*t+1112702 := by
    have h := Nat.mod_add_div n 1594323
    rw [hmod] at h
    exact h.symm.trans (Nat.add_comm _ _)
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · have hp := congrArg (fun u : ℕ => u%2) ht
    rw [hodd, Nat.add_mod, Nat.mul_mod, ht0] at hp
    norm_num at hp
  · let q := t/2
    have hq := Nat.mod_add_div t 2
    rw [ht1] at hq
    have heq : t=2*q + 1 := by exact hq.symm.trans (Nat.add_comm _ _)
    have hn : n=3188646*q+2707025 := by
      calc
        n = _ := ht
        _ = _ := by rw [heq]; ring
    refine ⟨3145728*q+2670587, Nat.add_pos_right _ (by decide), ?_, ?_, ?_⟩
    · rw [hn]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide)) (by decide)
    · rw [Nat.add_mod,Nat.mul_mod]
      norm_num
    · exact (replay_1112702 q).trans hn.symm

private theorem replay_290565365 (q : ℕ) :
    (collatzStep^[49]) (6442450944*q+268435451) = 6973568802*q+290565365 := by
  rw [show (49:ℕ)=47+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 6442450944 268435451 9663676416 402653177 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (47:ℕ)=44+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 9663676416 402653177 7247757312 301989883 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 7247757312 301989883 10871635968 452984825 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 10871635968 452984825 8153726976 339738619 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 8153726976 339738619 12230590464 509607929 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=34+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 12230590464 509607929 9172942848 382205947 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (34:ℕ)=32+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 9172942848 382205947 13759414272 573308921 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=29+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 13759414272 573308921 10319560704 429981691 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 10319560704 429981691 15479341056 644972537 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=24+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 15479341056 644972537 11609505792 483729403 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 11609505792 483729403 17414258688 725594105 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=19+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 17414258688 725594105 13060694016 544195579 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 13060694016 544195579 19591041024 816293369 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=14+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 19591041024 816293369 14693280768 612220027 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 14693280768 612220027 22039921152 918330041 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=9+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 22039921152 918330041 16529940864 688747531 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 16529940864 688747531 24794911296 1033121297 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 24794911296 1033121297 18596183472 774840973 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 18596183472 774840973 6973568802 290565365 q (by decide) (by decide) (by decide) (by decide)

private theorem witness_290565365 (n : ℕ) (hodd : n%2=1) (hmod : n%3486784401=290565365) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[49]) m = n := by
  let t := n/3486784401
  have ht : n=3486784401*t+290565365 := by
    have h := Nat.mod_add_div n 3486784401
    rw [hmod] at h
    exact h.symm.trans (Nat.add_comm _ _)
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · let q := t/2
    have hq := Nat.mod_add_div t 2
    rw [ht0] at hq
    have heq : t=2*q + 0 := by simpa only [q, zero_add, add_zero] using hq.symm
    have hn : n=6973568802*q+290565365 := by
      calc
        n = _ := ht
        _ = _ := by rw [heq]; ring
    refine ⟨6442450944*q+268435451, Nat.add_pos_right _ (by decide), ?_, ?_, ?_⟩
    · rw [hn]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide)) (by decide)
    · rw [Nat.add_mod,Nat.mul_mod]
      norm_num
    · exact (replay_290565365 q).trans hn.symm
  · have hp := congrArg (fun u : ℕ => u%2) ht
    rw [hodd, Nat.add_mod, Nat.mul_mod, ht1] at hp
    norm_num at hp

private theorem replay_2615088299 (q : ℕ) :
    (collatzStep^[49]) (6442450944*q+2415919099) = 6973568802*q+2615088299 := by
  rw [show (49:ℕ)=47+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 6442450944 2415919099 9663676416 3623878649 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (47:ℕ)=44+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 9663676416 3623878649 7247757312 2717908987 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (44:ℕ)=42+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 7247757312 2717908987 10871635968 4076863481 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 10871635968 4076863481 8153726976 3057647611 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=37+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 8153726976 3057647611 12230590464 4586471417 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (37:ℕ)=34+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 12230590464 4586471417 9172942848 3439853563 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (34:ℕ)=32+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 9172942848 3439853563 13759414272 5159780345 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=29+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 13759414272 5159780345 10319560704 3869835259 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 10319560704 3869835259 15479341056 5804752889 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=24+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 15479341056 5804752889 11609505792 4353564667 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 11609505792 4353564667 17414258688 6530347001 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=19+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 17414258688 6530347001 13060694016 4897760251 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 13060694016 4897760251 19591041024 7346640377 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=14+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 19591041024 7346640377 14693280768 5509980283 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 14693280768 5509980283 22039921152 8264970425 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=9+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 22039921152 8264970425 16529940864 6198727819 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,Function.iterate_add_apply,rowEdge 1 16529940864 6198727819 24794911296 9298091729 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=4+(2+1) by decide,Function.iterate_add_apply,rowEdge 2 24794911296 9298091729 18596183472 6973568797 q (by decide) (by decide) (by decide) (by decide)]
  exact rowEdge 3 18596183472 6973568797 6973568802 2615088299 q (by decide) (by decide) (by decide) (by decide)

private theorem witness_2615088299 (n : ℕ) (hodd : n%2=1) (hmod : n%3486784401=2615088299) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[49]) m = n := by
  let t := n/3486784401
  have ht : n=3486784401*t+2615088299 := by
    have h := Nat.mod_add_div n 3486784401
    rw [hmod] at h
    exact h.symm.trans (Nat.add_comm _ _)
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · let q := t/2
    have hq := Nat.mod_add_div t 2
    rw [ht0] at hq
    have heq : t=2*q + 0 := by simpa only [q, zero_add, add_zero] using hq.symm
    have hn : n=6973568802*q+2615088299 := by
      calc
        n = _ := ht
        _ = _ := by rw [heq]; ring
    refine ⟨6442450944*q+2415919099, Nat.add_pos_right _ (by decide), ?_, ?_, ?_⟩
    · rw [hn]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide)) (by decide)
    · rw [Nat.add_mod,Nat.mul_mod]
      norm_num
    · exact (replay_2615088299 q).trans hn.symm
  · have hp := congrArg (fun u : ℕ => u%2) ht
    rw [hodd, Nat.add_mod, Nat.mul_mod, ht1] at hp
    norm_num at hp

private theorem direct31 (n : ℕ) (hodd : n%2=1)
    (h : n%1594323∈([49820,1112702]:List ℕ)) :
    ∃ m i j : ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · obtain ⟨m,hm0,hmn,hm3,heq⟩ := witness_49820 n hodd h
    refine ⟨m,0,31,hm0,hmn,hm3,?_⟩
    simpa using heq.symm
  · obtain ⟨m,hm0,hmn,hm3,heq⟩ := witness_1112702 n hodd h
    refine ⟨m,0,31,hm0,hmn,hm3,?_⟩
    simpa using heq.symm


private theorem direct49 (n : ℕ) (hodd : n%2=1)
    (h : n%3486784401∈([290565365,2615088299]:List ℕ)) :
    ∃ m i j : ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · obtain ⟨m,hm0,hmn,hm3,heq⟩ := witness_290565365 n hodd h
    refine ⟨m,0,49,hm0,hmn,hm3,?_⟩
    simpa using heq.symm
  · obtain ⟨m,hm0,hmn,hm3,heq⟩ := witness_2615088299 n hodd h
    refine ⟨m,0,49,hm0,hmn,hm3,?_⟩
    simpa using heq.symm


private theorem trimGuard (n M r : ℕ) (big small : List ℕ)
    (hb : n%M∉big) (he : small=big.filter (fun v => decide (v%4608=r))) : n%M∉small := by
  intro hs
  rw [he] at hs
  exact hb (List.mem_filter.mp hs).1

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%124416∉[69467,110939]→n%147456∉[32603]→n%294912∉[41819,272219]→n%243≠167→n%1594323≠542705→n%1594323∉[49820,1112702]→n%3486784401∉[290565365,2615088299]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=1607→n%73728∉[1607,6215,10823,15431,20039,29255,38471,47687,52295,56903,66119,70727]→n%124416∉[10823,93767]→n%147456∉[24647]→n%294912∉[33863,264263]→n%243≠167→n%1594323≠542705→n%1594323∉[49820,1112702]→n%3486784401∉[290565365,2615088299]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 ha hb hc hd hres hcy h64 g hfail
  have hodd : n%2=1 := by
    have he : (n%4608)%2=1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
      rcases h0 with hx|hx|hx|hx <;> rw [hx] <;> decide
    exact (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4608)).symm.trans he
  by_cases h31 : n%1594323∈([49820,1112702]:List ℕ)
  · exact Or.inr (direct31 n hodd h31)
  by_cases h49 : n%3486784401∈([290565365,2615088299]:List ℕ)
  · exact Or.inr (direct49 n hodd h49)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
  rcases h0 with hx|hx|hx|hx
  · exact (h64 ((Nat.mod_mod_of_dvd n (by decide : 64 ∣ 4608)).symm.trans (by rw [hx] <;> decide))).elim
  · exact h1 n hn hx (trimGuard n 73728 347 _ _ ha (by decide)) (trimGuard n 124416 347 _ _ hb (by decide)) (trimGuard n 147456 347 _ _ hc (by decide)) (trimGuard n 294912 347 _ _ hd (by decide)) hres hcy h31 h49 hfail
  · exact (h64 ((Nat.mod_mod_of_dvd n (by decide : 64 ∣ 4608)).symm.trans (by rw [hx] <;> decide))).elim
  · exact h2 n hn hx (trimGuard n 73728 1607 _ _ ha (by decide)) (trimGuard n 124416 1607 _ _ hb (by decide)) (trimGuard n 147456 1607 _ _ hc (by decide)) (trimGuard n 294912 1607 _ _ hd (by decide)) hres hcy h31 h49 hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
