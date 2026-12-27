import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop := ReplayGoal 104403456 0 [(11, true)] ∧ ReplayGoal 104403468 0 [(11, true), (27, true)] ∧ ReplayGoal 108638988 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 112896672 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 110764545 0 [(11, false), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 108638988 0 [(11, false), (27, false), (43, false), (59, false)] ∧ ReplayGoal 107688448 0 [(11, false), (27, false)] ∧ ReplayGoal 107688448 0 [(11, false), (27, true)] ∧ ReplayGoal 104403456 0 [(11, false)] ∧ ReplayGoal 108597792 0 [(11, false), (27, true)] ∧ ReplayGoal 104403468 0 [(11, false), (27, true), (43, true), (59, false), (75, true)] ∧ ReplayGoal 112986272 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, true), (27, false), (43, false)] ∧ ReplayGoal 106500640 0 [(11, false)] ∧ ReplayGoal 104403468 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 104403468 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 107688448 0 [(11, true)] ∧ ReplayGoal 104403488 0 [(11, false), (27, false)] ∧ ReplayGoal 108638976 0 [(11, false), (27, true)] ∧ ReplayGoal 112896672 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 108638976 0 [(11, true)] ∧ ReplayGoal 110764545 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 106500640 0 [(11, true)] ∧ ReplayGoal 104403488 0 [(11, true)] ∧ ReplayGoal 107328256 0 [(11, false), (27, true)] ∧ ReplayGoal 112986272 0 [(11, true)] ∧ ReplayGoal 104403488 0 [(11, false), (27, true)] ∧ ReplayGoal 108638988 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 108630560 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 117737728 0 [(11, false)] ∧ ReplayGoal 104403468 0 [(11, true), (27, false)] ∧ ReplayGoal 112896672 0 [(11, false), (27, true)] ∧ ReplayGoal 108597792 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 113019040 0 [(11, false)] ∧ True
def H4 : Prop := ReplayGoal 112986272 0 [(11, false), (27, true)] ∧ ReplayGoal 110764545 0 [(11, true)] ∧ ReplayGoal 107328256 0 [(11, true)] ∧ ReplayGoal 113019040 0 [(11, true)] ∧ ReplayGoal 110764545 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 112896672 0 [(11, true)] ∧ ReplayGoal 108630560 0 [(11, true)] ∧ ReplayGoal 107328256 0 [(11, false), (27, false)] ∧ ReplayGoal 104403468 0 [(11, false), (27, true), (43, true), (59, true)] ∧ ReplayGoal 104403468 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 108597792 0 [(11, true)] ∧ ReplayGoal 104403468 0 [(11, false), (27, false), (43, false), (59, false), (75, true)] ∧ ReplayGoal 108630560 0 [(11, false), (27, true)] ∧ ReplayGoal 108638976 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, true), (27, true)] ∧ ReplayGoal 112896672 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 104403468 0 [(11, false), (27, false), (43, false), (59, false), (75, false)] ∧ ReplayGoal 117737728 0 [(11, true)] ∧ ReplayGoal 104403468 0 [(11, false), (27, true), (43, true), (59, false), (75, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([104403456, 104403468, 104403488, 106500640, 107328256, 107688448, 108597792, 108630560, 108638976, 108638988, 110764545, 112896672, 112986272, 113019040, 117737728] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.2.1
    · exact h1.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf) (cubeSplit 43 cubeLeaf (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) cubeLeaf))) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false), (75, false)], [(11, false), (27, false), (43, false), (59, false), (75, true)], [(11, false), (27, false), (43, false), (59, true)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true), (59, false), (75, false)], [(11, false), (27, true), (43, true), (59, false), (75, true)], [(11, false), (27, true), (43, true), (59, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.1
    · exact h4.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.1
    · exact h2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false)], [(11, false), (27, false), (43, false), (59, true)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h3.2.1
    · exact h4.2.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h4.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.1
    · exact h4.1
    · exact h3.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
