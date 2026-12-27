import OMAStatements.S_oeis_a204214
import Mathlib

-- Source: https://oeis.org/A204214
-- Credit: @VashaTS
open Finset OMA.S_oeis_a204214 PowerSeries
def s (n i j:ℕ):=∑ x∈range (n+i+1),2*((n+1+min j x-(x-n):ℕ):ℤ)
theorem B (n:ℕ):12*(a n:ℤ)=(n+1)^2*(23*n^2+28*n+12):=by
  have L i j (h:i≤n)(k:j≤n):s n i j=2*(n+i+1)*(n+j+1)-j*(j+1)-i*(i+1):=(sum_range_induction _ (fun m=>(2*m*(n+j+1)-j*(j+1)+↑(j-m)*(j-m+1)-↑(m-n)*(m-n-1):ℤ)) (by simp) _ fun x l=>by grind).trans (by grind)
  have K i (h:i≤n):∑ j∈range (n+1),3*s n i j=_:=sum_range_induction _ (fun v=>(v*(3*(n+i+1)*(2*n+v+1)-v^2+1-3*i*(i+1)):ℤ)) (by simp) _ fun j l=>by grind
  have:∑ i∈range (n+1),2*∑ j∈range (n+1),3*s n i j=_:=sum_range_induction _ (fun u=>(u*(n+1)*(3*(2*n+u+1)*(3*n+2)-2*u^2-2*n^2-4*n+2):ℤ)) (by simp) _ fun j l=>by grind
  rw [show a n=∑ i∈range (n+1),∑ j∈range (n+1),∑ x∈range (n+i+1),(n+1+min j x-(x-n)) by
    simp only [←Nat.card_Ico,←card_sigma]
    rw [←Set.ncard_coe_finset]
    refine (Set.InvOn.bijOn (f:=fun x=>⟨x 1,x 4,x 2,x 3⟩) (f':=fun t=>![0,t.1,t.2.2.1,t.2.2.2,t.2.1,0]) ⟨?_,fun _ _=>rfl⟩ ?_ ?_).ncard_eq <;> intro x h <;> simp [arrays,abs_le,Fin.forall_fin_succ,funext_iff] at h ⊢ <;> grind]
  simp [s,←mul_sum] at *
  linarith
theorem OMA.solution : type_of% @OMA.S_oeis_a204214.main := by
  have B:=B
  constructor
  · qify at B
    ext (_|_|_|_|_|_|n) <;> simp [pow_succ,mul_add,mul_sub,←mul_assoc,coeff_X,-eq_intCast,←map_ofNat C] <;> grind
  rintro (_|_|_|_|_|n) h <;> simp at h
  simp
  grind
