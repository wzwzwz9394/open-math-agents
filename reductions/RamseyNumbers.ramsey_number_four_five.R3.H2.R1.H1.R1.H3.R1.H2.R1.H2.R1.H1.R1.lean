import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ReplayGoal 12931584 0 [] ∧ ReplayGoal 15062688 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 15061504 0 [(11, false), (27, false)] ∧ ReplayGoal 15062688 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 15062688 0 [(11, false), (27, true), (43, false), (59, true)] ∧ True
def H2 : Prop := ReplayGoal 15062688 0 [(11, true), (27, true)] ∧ ReplayGoal 15062688 0 [(11, true), (27, false), (43, false), (59, true)] ∧ ReplayGoal 15054720 0 [(11, false)] ∧ ReplayGoal 15062688 0 [(11, false), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 6705664 0 [] ∧ ReplayGoal 23779840 0 [(11, true)] ∧ ReplayGoal 16077312 0 [(11, false)] ∧ ReplayGoal 15062688 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 15054720 0 [(11, true)] ∧ ReplayGoal 24014976 0 [(11, true)] ∧ ReplayGoal 16516256 0 [(11, true)] ∧ ReplayGoal 23779840 0 [(11, false), (27, true)] ∧ ReplayGoal 15062688 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 10834432 0 [(11, false), (27, true)] ∧ ReplayGoal 15558944 0 [(11, false)] ∧ ReplayGoal 23763456 0 [(11, false)] ∧ ReplayGoal 15062688 0 [(11, true), (27, false), (43, false), (59, false)] ∧ ReplayGoal 15028736 0 [(11, false)] ∧ ReplayGoal 6466304 0 [(11, false), (27, false)] ∧ ReplayGoal 16516256 0 [(11, false), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 23779840 0 [(11, false), (27, false)] ∧ ReplayGoal 15062688 0 [(11, false), (27, false), (43, false), (59, false)] ∧ ReplayGoal 10834432 0 [(11, false), (27, false)] ∧ ReplayGoal 6402816 0 [] ∧ ReplayGoal 10834432 0 [(11, true)] ∧ ReplayGoal 24014976 0 [(11, false), (27, true)] ∧ ReplayGoal 16516256 0 [(11, false), (27, true)] ∧ ReplayGoal 24014976 0 [(11, false), (27, false)] ∧ ReplayGoal 15061504 0 [(11, true)] ∧ ReplayGoal 16077312 0 [(11, true)] ∧ ReplayGoal 23763456 0 [(11, true)] ∧ ReplayGoal 6466304 0 [(11, false), (27, true)] ∧ ReplayGoal 6466304 0 [(11, true), (27, false)] ∧ ReplayGoal 15558944 0 [(11, true)] ∧ ReplayGoal 6466304 0 [(11, true), (27, true)] ∧ ReplayGoal 15028736 0 [(11, true)] ∧ ReplayGoal 15061504 0 [(11, false), (27, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([6402816, 6466304, 6705664, 10834432, 12931584, 15028736, 15054720, 15061504, 15062688, 15558944, 16077312, 16516256, 23763456, 23779840, 24014976] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h1.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.1
    · exact h3.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false)], [(11, false), (27, false), (43, false), (59, true)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false), (59, false)], [(11, true), (27, false), (43, false), (59, true)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.1
    · exact h3.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.1
    · exact h1.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h3.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
