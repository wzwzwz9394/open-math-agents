import OMAStatements.S_oeis_a199944
import Mathlib

-- Source: https://oeis.org/A199944
-- Credit: @ceejcake
open Finset OMA.S_oeis_a199944 PowerSeries
noncomputable def S (n:ℕ):=(Icc (-n:ℤ) n).erase 0
theorem OMA.solution : type_of% @OMA.S_oeis_a199944.main := by
  have B n:(a n:ℤ)=8*n^3-10*n^2+6*n-2*(n%2):=by
    have d:∑ x∈S n,x%2=n+(n%2):=by
      rw [S,sum_erase _ (by rfl),sum_Icc_of_even_eq_range (by intro;simp)]
      induction n <;> simp_all [sum_range_succ] <;> grind
    have c:(#(S n):ℤ)=2*n:=by simp [S];grind
    rw [show a n=#((S n).sigma fun x=>(S n).sigma fun y=>{z∈S n|z-x≠0∧y-z≠0∧y-2*z+x≠0}) by
      apply card_nbij' (fun t=>⟨t.1,t.2.2,t.2.1⟩) (fun t=>(t.1,t.2.2,t.2.1)) <;> intro <;> grind [S]]
    push_cast [card_sigma]
    trans ∑ x∈S n,∑ y∈S n,(2*n-3+x%2+y%2-2*(x%2)*(y%2)+(if y=x then 2 else 0)+if y=-x then 1 else 0:ℤ)
    · refine sum_congr rfl fun x h=>sum_congr rfl fun y k=>?_
      rw [show filter _ _=S n \ {x,y,if x+y≠0∧2∣x+y then (x+y)/2 else x} by grind [S],card_sdiff_of_subset (by grind [S])]
      grind [S,card_insert_eq_ite,card_singleton,Int.emod_two_eq x]
    simp [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,d,c,show ∀ x,-x∈S n↔x∈S n by grind [S]]
    grind [Int.emod_two_eq n]
  refine ⟨?_,by grind,by grind⟩
  rw [mul_comm]
  ext (_|_|_|_|_|n) <;> simp [pow_succ,mul_add,mul_sub,←mul_assoc,coeff_X,-eq_intCast,←map_ofNat C] <;> grind
