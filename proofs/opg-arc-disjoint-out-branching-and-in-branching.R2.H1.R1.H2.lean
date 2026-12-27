import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1

/-! Select one predecessor at strictly smaller distance for each non-root vertex. -/

-- Step opg-arc-disjoint-out-branching-and-in-branching.R2.H1.R1.H2
-- Credit: @qwe75983 with OpenAI Codex

open Relation

theorem OMA.solution : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1.H2 := by
  classical
  intro V _ R u reach
  let walk : ℕ → V → Prop := Nat.rec (motive := fun _ => V → Prop)
    (fun v => v = u) (fun _ prev v => ∃ x, prev x ∧ R x v)
  have existsLen (v : V) : ∃ n, walk n v := by
    induction reach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ edge ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, _, hn, edge⟩
  let d (v : V) := Nat.find (existsLen v)
  have prev (v : V) (hne : v ≠ u) : ∃ x, R x v ∧ d x < d v := by
    have hv : walk (d v) v := Nat.find_spec (existsLen v)
    cases h : d v with
    | zero => rw [h] at hv; exact (hne hv).elim
    | succ n =>
      rw [h] at hv
      obtain ⟨x, hx, edge⟩ := hv
      exact ⟨x, edge, Nat.lt_succ_of_le (Nat.find_min' (existsLen x) hx)⟩
  choose parent hp using prev
  let T := fun x y => ∃ h : y ≠ u, x = parent y h
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rintro _ y ⟨h, rfl⟩
    exact (hp y h).1
  · rintro _ ⟨h, _⟩
    exact h rfl
  · intro w hw
    exact ⟨parent w hw, ⟨hw, rfl⟩, fun _ h => Exists.choose_spec h⟩
  · intro w
    induction w using (measure d).wf.induction with
    | h w ih =>
      by_cases hw : w = u
      · subst w
        exact .refl
      · exact (ih (parent w hw) (hp w hw).2).tail ⟨hw, rfl⟩
