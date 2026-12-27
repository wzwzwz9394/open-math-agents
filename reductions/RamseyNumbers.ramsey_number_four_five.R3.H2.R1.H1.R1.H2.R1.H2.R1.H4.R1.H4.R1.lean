import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop := ReplayGoal 239380228 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 220928512 0 [(11, true)] ∧ ReplayGoal 237185792 0 [(11, true)] ∧ ReplayGoal 220944496 0 [(11, false), (27, true), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 226528000 0 [(11, true)] ∧ ReplayGoal 237383808 0 [(11, true)] ∧ ReplayGoal 237452032 0 [(11, false), (27, false)] ∧ ReplayGoal 237048320 0 [] ∧ True
def H3 : Prop := ReplayGoal 239380228 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 239380228 0 [(11, false), (27, true), (43, true), (59, false)] ∧ ReplayGoal 220944496 0 [(11, true), (27, true)] ∧ ReplayGoal 237447936 0 [(11, false)] ∧ ReplayGoal 220944896 0 [(11, false)] ∧ ReplayGoal 237452032 0 [(11, false), (27, true)] ∧ ReplayGoal 237185792 0 [(11, false)] ∧ ReplayGoal 226594560 0 [(11, false)] ∧ True
def H4 : Prop := ReplayGoal 239380228 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 220944496 0 [(11, true), (27, false)] ∧ ReplayGoal 226528000 0 [(11, false)] ∧ ReplayGoal 220928512 0 [(11, false)] ∧ ReplayGoal 237383808 0 [(11, false)] ∧ ReplayGoal 237318912 0 [(11, false), (27, true)] ∧ ReplayGoal 237447936 0 [(11, true)] ∧ ReplayGoal 220944496 0 [(11, false), (27, false)] ∧ ReplayGoal 237318912 0 [(11, false), (27, false)] ∧ ReplayGoal 237452032 0 [(11, true)] ∧ ReplayGoal 220944496 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 237452160 0 [] ∧ ReplayGoal 239380228 0 [(11, true)] ∧ ReplayGoal 226594560 0 [(11, true)] ∧ ReplayGoal 239380228 0 [(11, false), (27, true), (43, true), (59, true)] ∧ ReplayGoal 237318912 0 [(11, true)] ∧ ReplayGoal 220944896 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([220928512, 220944496, 220944896, 226528000, 226594560, 237048320, 237185792, 237318912, 237383808, 237447936, 237452032, 237452160, 239380228] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h4.2.1
    · exact h3.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.1
    · exact h1.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.2.2.2.1
    · exact h2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf))) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true), (59, false)], [(11, false), (27, true), (43, true), (59, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h4.1
    · exact h3.1
    · exact h3.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
