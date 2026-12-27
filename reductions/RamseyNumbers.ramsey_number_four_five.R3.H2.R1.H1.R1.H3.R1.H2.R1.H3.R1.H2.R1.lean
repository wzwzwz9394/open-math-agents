import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := ReplayGoal 97191424 0 [(11, false), (27, false)] ∧ ReplayGoal 98240000 0 [(11, true)] ∧ ReplayGoal 86710784 0 [(11, false), (27, false)] ∧ ReplayGoal 83148960 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 104368432 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 81338464 0 [(11, false), (27, true), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 81338464 0 [(11, true), (27, true)] ∧ ReplayGoal 104368432 0 [(11, true), (27, true)] ∧ ReplayGoal 97978240 0 [] ∧ ReplayGoal 104368432 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 90427904 0 [(11, true)] ∧ ReplayGoal 103230208 0 [(11, false), (27, true)] ∧ True
def H3 : Prop := ReplayGoal 82944768 0 [(11, false), (27, true)] ∧ ReplayGoal 104368432 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 87626240 0 [(11, false)] ∧ ReplayGoal 86577664 0 [(11, true)] ∧ ReplayGoal 81338464 0 [(11, false), (27, false)] ∧ ReplayGoal 102236172 0 [] ∧ ReplayGoal 82944768 0 [(11, true)] ∧ ReplayGoal 86710784 0 [(11, false), (27, true)] ∧ ReplayGoal 86710784 0 [(11, true)] ∧ ReplayGoal 86577664 0 [(11, false)] ∧ ReplayGoal 81338464 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 103230208 0 [(11, true)] ∧ ReplayGoal 81084512 0 [(11, true)] ∧ ReplayGoal 97191424 0 [(11, true)] ∧ ReplayGoal 90427904 0 [(11, false), (27, false)] ∧ ReplayGoal 104368432 0 [(11, true), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 103230208 0 [(11, false), (27, false)] ∧ ReplayGoal 94849792 0 [(11, false), (27, false)] ∧ ReplayGoal 81338464 0 [(11, true), (27, false)] ∧ ReplayGoal 87626240 0 [(11, true)] ∧ ReplayGoal 83148960 0 [(11, true)] ∧ ReplayGoal 83148960 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 98240000 0 [(11, false)] ∧ ReplayGoal 104368432 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 90427904 0 [(11, false), (27, true)] ∧ ReplayGoal 83148960 0 [(11, false), (27, false)] ∧ ReplayGoal 97191424 0 [(11, false), (27, true)] ∧ ReplayGoal 81084512 0 [(11, false), (27, false)] ∧ ReplayGoal 94849792 0 [(11, true)] ∧ ReplayGoal 82944768 0 [(11, false), (27, false)] ∧ ReplayGoal 94849792 0 [(11, false), (27, true)] ∧ ReplayGoal 81084512 0 [(11, false), (27, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([81084512, 81338464, 82944768, 83148960, 86577664, 86710784, 87626240, 90427904, 94849792, 97191424, 97978240, 98240000, 102236172, 103230208, 104368432] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.1
    · exact h4.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.1
    · exact h3.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h4.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.1
    · exact h4.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.2.2.2.2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.1
    · exact h2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.1
    · exact h4.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
