import OMAStatements.S_mo_49479
import Mathlib

-- Problem: mo-49479
-- Upstream: https://mathoverflow.net/questions/49479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_49479

def lift {G R : Type} [Group G] [CommRing R] (f : G → R)
    (h₁ : f 1 = 0) (hm : ∀ x y, f (x * y) = f x + f y) :
    G →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun x := ⟨!![1, f x; 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    change (!![1, f 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) = 1
    rw [h₁, Matrix.one_fin_two]
  map_mul' x y := by
    apply Subtype.ext
    change (!![1, f (x * y); 0, 1] : Matrix (Fin 2) (Fin 2) R) =
      !![1, f x; 0, 1] * !![1, f y; 0, 1]
    simp [hm, add_comm]

end OMA.Aux_mo_49479

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  constructor
  · intro R _
    let φ := OMA.Aux_mo_49479.lift (Multiplicative.toAdd : Multiplicative R → R)
      rfl (fun _ _ => rfl)
    refine ⟨φ, ?_, fun _ => rfl, ?_⟩
    · intro x y h
      exact congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) R => A 0 1) h
    · intro a n
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      rfl
  · intro G R _ _ ψ
    constructor
    · rintro ⟨ρ, h⟩
      constructor
      · have e := h 1
        rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two] at e
        exact congrArg (fun A => A 0 1) e.symm
      · intro g k
        have e := h (g * k)
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, h, h, Matrix.mul_fin_two] at e
        simpa [add_comm] using congrArg (fun A => A 0 1) e.symm
    · rintro ⟨h₁, hm⟩
      exact ⟨OMA.Aux_mo_49479.lift ψ h₁ hm, fun _ => rfl⟩
