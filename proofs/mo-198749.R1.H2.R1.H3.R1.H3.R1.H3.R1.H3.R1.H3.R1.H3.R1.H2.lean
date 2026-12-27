import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @remuonageru

/-! A shortest word gives both the distance to a state and a predecessor.
Since the action uses foldr, the outermost move is the head. -/

private lemma shortestWord (run : List Bool → ℕ) (i : ℕ) (h : ∃ w, run w = i) :
    ∃ w : List Bool, run w = i ∧ ∀ v : List Bool, run v = i → w.length ≤ v.length := by
  obtain ⟨w, hw, hmin⟩ := (measure (List.length (α := Bool))).wf.has_min
    {v | run v = i} h
  exact ⟨w, hw, fun v hv => le_of_not_gt (hmin v hv)⟩

private lemma readTable {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n ta tc hn ha hc reach
  let run : List Bool → ℕ := fun w => w.foldr (fun b x => if b then tc x else ta x) 0
  have inside (w : List Bool) : run w < n := by
    induction w with
    | nil => exact hn
    | cons b w ih =>
      cases b with
      | false => exact ha _ ih
      | true => exact hc _ ih
  have select (i : ℕ) : ∃ w : List Bool, i < n →
      run w = i ∧ ∀ v : List Bool, run v = i → w.length ≤ v.length := by
    by_cases hi : i < n
    · obtain ⟨w, hw⟩ := shortestWord run i (reach i hi)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => (hi h).elim⟩
  choose path hpath using select
  let dist (i : ℕ) := (path i).length
  let parent (i : ℕ) := run (path i).tail
  refine ⟨(List.range n).map dist, (List.range n).map parent, by simp, by simp, ?_, ?_⟩
  · rw [readTable hn]
    exact Nat.eq_zero_of_le_zero ((hpath 0 hn).2 [] rfl)
  · intro i hi hne
    have he := (hpath i hi).1
    obtain ⟨b, v, hw⟩ : ∃ (b : Bool) (v : List Bool), path i = b :: v := by
      cases hw : path i with
      | nil =>
        rw [hw] at he
        exact (hne he.symm).elim
      | cons b v => exact ⟨b, v, rfl⟩
    rw [hw] at he
    have hp : parent i = run v := by simp [parent, hw]
    dsimp only
    rw [readTable hi, hp, readTable (inside v), readTable hi]
    refine ⟨inside v, ?_, ?_⟩
    · have hle := (hpath (run v) (inside v)).2 v rfl
      simp only [dist, hw, List.length_cons]
      exact Nat.lt_succ_of_le hle
    · cases b with
      | false => exact Or.inl he
      | true => exact Or.inr he
