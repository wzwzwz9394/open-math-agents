import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1

def H1 : Prop := ReplayGoal 140923392 0 [(11, false), (27, false)] ∧ ReplayGoal 121412016 0 [(11, true)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 145035008 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 127796308 0 [(11, false), (27, true), (43, true), (59, false)] ∧ ReplayGoal 123536672 0 [(11, true)] ∧ True
def H2 : Prop := ReplayGoal 146017024 0 [(11, true)] ∧ ReplayGoal 121412016 0 [(11, false)] ∧ ReplayGoal 146844416 0 [(11, false), (27, true)] ∧ ReplayGoal 145052160 0 [(11, true)] ∧ ReplayGoal 145035008 0 [(11, true)] ∧ ReplayGoal 146017024 0 [(11, false), (27, false)] ∧ ReplayGoal 123277576 0 [(11, false), (27, false)] ∧ ReplayGoal 127796308 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 140906240 0 [(11, false), (27, false)] ∧ ReplayGoal 140906240 0 [(11, false), (27, true)] ∧ ReplayGoal 149694720 0 [(11, false), (27, true)] ∧ ReplayGoal 145048736 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 146017024 0 [(11, false), (27, true)] ∧ ReplayGoal 123536672 0 [(11, false), (27, true)] ∧ ReplayGoal 123536672 0 [(11, false), (27, false)] ∧ True
def H3 : Prop := ReplayGoal 145035008 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 140906240 0 [(11, true)] ∧ ReplayGoal 145052160 0 [(11, false), (27, false)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, true), (59, false), (75, true)] ∧ ReplayGoal 136393472 0 [] ∧ ReplayGoal 145048736 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 145048736 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 145052160 0 [(11, false), (27, true)] ∧ ReplayGoal 146844416 0 [(11, true)] ∧ ReplayGoal 127796352 0 [(11, true)] ∧ ReplayGoal 145048736 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 145048736 0 [(11, true), (27, false), (43, false)] ∧ ReplayGoal 149694720 0 [(11, false), (27, false)] ∧ ReplayGoal 145035008 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 127796308 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 146844416 0 [(11, false), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 127796308 0 [(11, true)] ∧ ReplayGoal 123277576 0 [(11, false), (27, true)] ∧ ReplayGoal 123277576 0 [(11, true)] ∧ ReplayGoal 127796352 0 [(11, false), (27, false)] ∧ ReplayGoal 149694720 0 [(11, true)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, false), (59, false)] ∧ ReplayGoal 145048736 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, true), (59, false), (75, false), (91, false)] ∧ ReplayGoal 127796308 0 [(11, false), (27, false), (43, true), (59, false), (75, false), (91, true)] ∧ ReplayGoal 140923392 0 [(11, true)] ∧ ReplayGoal 136385024 0 [] ∧ ReplayGoal 145048736 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 145035008 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 145048736 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 145048736 0 [(11, true), (27, true)] ∧ ReplayGoal 127796308 0 [(11, false), (27, true), (43, true), (59, true)] ∧ ReplayGoal 127796352 0 [(11, false), (27, true)] ∧ ReplayGoal 140923392 0 [(11, false), (27, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([121412016, 123277576, 123536672, 127796308, 127796352, 136385024, 136393472, 140906240, 140923392, 145035008, 145048736, 145052160, 146017024, 146844416, 149694720] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.1
    · exact h4.2.1
    · exact h4.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) (cubeSplit 59 (cubeSplit 75 (cubeSplit 91 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) (cubeSplit 59 cubeLeaf cubeLeaf))) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false)], [(11, false), (27, false), (43, false), (59, true)], [(11, false), (27, false), (43, true), (59, false), (75, false), (91, false)], [(11, false), (27, false), (43, true), (59, false), (75, false), (91, true)], [(11, false), (27, false), (43, true), (59, false), (75, true)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true), (59, false)], [(11, false), (27, true), (43, true), (59, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
    · exact h1.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
