import OMAReductions.R_mo_509684_R1

-- Reduction mo-509684.R1.H2.R1 of step mo-509684.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_509684_R1_H2_R1

/-- A single modular certificate in the range extending up to the cube of the smaller power. -/
def H1 : Prop := ∀ (a b : ℕ), 1 < a → a < b → b ≤ 3*a →
  let N : ℕ := 2^b+2^a+1
  (5 : ZMod N)^((N-1)/2) = -1 → N.Prime

/-- The distribution problem for the fixed-base modular test on the balanced exponent region. -/
def H2 : Prop := ∀ B : ℕ, ∃ u v : ℕ,
  let a := 10+60*u
  let b := 7+60*v
  let N : ℕ := 2^a+2^b+1
  B < N ∧ max a b ≤ 3*min a b ∧ (5 : ZMod N)^((N-1)/2) = -1

theorem main : H1 → H2 → OMA.R_mo_509684_R1.H2 := by
  intro htest hmany
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨u,v,hB,hbal,hcert⟩ := hmany B
  let a := 10+60*u
  let b := 7+60*v
  let N : ℕ := 2^a+2^b+1
  change max a b ≤ 3*min a b at hbal
  change (5 : ZMod N)^((N-1)/2) = -1 at hcert
  refine ⟨N,⟨?_,u,v,rfl⟩,hB⟩
  rcases lt_or_gt_of_ne (show a≠b by dsimp [a,b]; omega) with hab|hba
  · rw [max_eq_right hab.le,min_eq_left hab.le] at hbal
    have he : N=2^b+2^a+1 := by dsimp [N]; ac_rfl
    rw [he] at hcert ⊢
    exact htest a b (by dsimp [a]; omega) hab hbal hcert
  · rw [max_eq_left hba.le,min_eq_right hba.le] at hbal
    exact htest b a (by dsimp [b]; omega) hba hbal hcert

end OMA.R_mo_509684_R1_H2_R1
