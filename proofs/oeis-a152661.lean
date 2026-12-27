import OMAStatements.S_oeis_a152661

open OMA.S_oeis_a152661 Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a152661.main := by
  and_intros <;> intro t <;> obtain ⟨i,rfl|rfl⟩ : ∃i,t=2*i∨t=2*i+1 := ⟨t/2,by omega⟩ <;>
  simp +arith [sameParity,evenOddPairs,mul_add_div,factorial_succ] <;> grind
