import OMAReductions.R_mo_404618_R3

-- PROVENANCE by Rocky
-- Reduction mo-404618.R3.H2.R1 of step mo-404618.R3.H2

/-!
Split the nonempty-mirror descent mo-404618.R3.H2 by the sign of the vertical
offset y of the right ant.

H1 is the lower half: y < 0.
H2 is the upper half: 0 ≤ y.

Every even y is either negative or nonnegative, and both halves keep the
same mirror test, the same no-head-on hypothesis on the first half of the
segment, and the same nonempty-board hypothesis at positive multiples of
four. The two halves therefore imply the parent step.
-/

namespace OMA.R_mo_404618_R3_H2_R1

open OMA.S_mo_404618

/-- Lower half: the right ant starts strictly below the left ant, y < 0. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → Odd x.natAbs → Even y.natAbs → y < 0 →
    11 ≤ x.natAbs + y.natAbs →
    let run := fun t : ℕ => step^[t] (initial (0,0) (x,y))
    let c : Cell := (x,y-1)
    let mirror := fun t : ℕ =>
      (run t).black.image (fun z => c-z) = (run t).black ∧
      (run t).first.direction = (run t).second.direction ∧
      (run t).first.position + (run t).second.position = c + (run t).first.direction
    ∀ n : ℕ, 0 < n →
      (∀ i ≤ 2*n, (run i).first ≠
        ⟨(run i).second.position - (run i).second.direction, -(run i).second.direction⟩) →
      (∀ j : ℕ, 0 < j → j ≤ n → (run (4*j)).black ≠ ∅) →
      mirror (4*n) → ∃ k : ℕ, 0 < k ∧ k < 4*n ∧ mirror k

/-- Upper half: the right ant starts on or above the left ant, 0 ≤ y. -/
def H2 : Prop :=
  ∀ x y : ℤ, 0 < x → Odd x.natAbs → Even y.natAbs → 0 ≤ y →
    11 ≤ x.natAbs + y.natAbs →
    let run := fun t : ℕ => step^[t] (initial (0,0) (x,y))
    let c : Cell := (x,y-1)
    let mirror := fun t : ℕ =>
      (run t).black.image (fun z => c-z) = (run t).black ∧
      (run t).first.direction = (run t).second.direction ∧
      (run t).first.position + (run t).second.position = c + (run t).first.direction
    ∀ n : ℕ, 0 < n →
      (∀ i ≤ 2*n, (run i).first ≠
        ⟨(run i).second.position - (run i).second.direction, -(run i).second.direction⟩) →
      (∀ j : ℕ, 0 < j → j ≤ n → (run (4*j)).black ≠ ∅) →
      mirror (4*n) → ∃ k : ℕ, 0 < k ∧ k < 4*n ∧ mirror k

theorem main : H1 → H2 → OMA.R_mo_404618_R3.H2 := by
  intro h1 h2
  unfold OMA.R_mo_404618_R3.H2
  intro x y hx ho he hfar
  dsimp only
  intro n hn hsafe hblank hmir
  by_cases hy : y < 0
  · exact h1 x y hx ho he hy hfar n hn hsafe hblank hmir
  · exact h2 x y hx ho he (by omega) hfar n hn hsafe hblank hmir

end OMA.R_mo_404618_R3_H2_R1
