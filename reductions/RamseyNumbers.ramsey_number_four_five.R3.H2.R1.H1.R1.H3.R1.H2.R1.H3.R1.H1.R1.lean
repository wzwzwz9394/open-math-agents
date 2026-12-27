import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop := ReplayGoal 80945728 0 [(11, false), (27, false)] ∧ ReplayGoal 74858768 0 [(11, true), (27, true)] ∧ ReplayGoal 57470980 0 [(11, false), (27, true)] ∧ ReplayGoal 57985312 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 57985312 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 74858768 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 57985312 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 61829121 0 [(11, true)] ∧ True
def H2 : Prop := ReplayGoal 57985312 0 [(11, false), (27, false), (43, false), (59, false)] ∧ ReplayGoal 57985312 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 57075968 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 61797524 0 [(11, false), (27, false)] ∧ ReplayGoal 73880064 0 [(11, true)] ∧ ReplayGoal 61829121 0 [(11, false)] ∧ ReplayGoal 60178433 0 [(11, false), (27, true)] ∧ ReplayGoal 55406594 0 [(11, false), (27, false)] ∧ True
def H3 : Prop := ReplayGoal 57985312 0 [(11, true)] ∧ ReplayGoal 74654464 0 [(11, false), (27, true)] ∧ ReplayGoal 73880064 0 [(11, false), (27, true)] ∧ ReplayGoal 73880064 0 [(11, false), (27, false)] ∧ ReplayGoal 60178433 0 [(11, false), (27, false)] ∧ ReplayGoal 74858768 0 [(11, false), (27, true)] ∧ ReplayGoal 63860737 0 [] ∧ ReplayGoal 57075968 0 [(11, false), (27, false)] ∧ ReplayGoal 60163200 0 [(11, false), (27, false)] ∧ ReplayGoal 57470980 0 [(11, false), (27, false)] ∧ ReplayGoal 60163200 0 [(11, true)] ∧ ReplayGoal 60178433 0 [(11, true)] ∧ ReplayGoal 57075968 0 [(11, true)] ∧ ReplayGoal 74654464 0 [(11, true)] ∧ ReplayGoal 57985312 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 57470980 0 [(11, true)] ∧ True
def H4 : Prop := ReplayGoal 80945728 0 [(11, false), (27, true)] ∧ ReplayGoal 61782144 0 [(11, false), (27, false)] ∧ ReplayGoal 61782144 0 [(11, true)] ∧ ReplayGoal 61797524 0 [(11, false), (27, true)] ∧ ReplayGoal 55406594 0 [(11, false), (27, true)] ∧ ReplayGoal 74654464 0 [(11, false), (27, false)] ∧ ReplayGoal 74858768 0 [(11, true), (27, false)] ∧ ReplayGoal 74858768 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 57075968 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 59666433 0 [] ∧ ReplayGoal 60163200 0 [(11, false), (27, true)] ∧ ReplayGoal 61782144 0 [(11, false), (27, true)] ∧ ReplayGoal 80945728 0 [(11, true)] ∧ ReplayGoal 57985312 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 61797524 0 [(11, true)] ∧ ReplayGoal 55406594 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([55406594, 57075968, 57470980, 57985312, 59666433, 60163200, 60178433, 61782144, 61797524, 61829121, 63860737, 73880064, 74654464, 74858768, 80945728] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false)], [(11, false), (27, false), (43, false), (59, true)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h1.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.1
    · exact h1.2.2.2.2.1
    · exact h3.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.1
    · exact h4.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.1
    · exact h3.2.2.1
    · exact h2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.1
    · exact h3.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h1.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.1
    · exact h4.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
