import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := ReplayGoal 32625152 0 [(11, false), (27, false)] ∧ ReplayGoal 32951040 0 [(11, false), (27, true)] ∧ ReplayGoal 32951040 0 [(11, true)] ∧ ReplayGoal 41005824 0 [(11, false), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 33108736 0 [(11, false), (27, true)] ∧ ReplayGoal 33141504 0 [(11, true)] ∧ ReplayGoal 32471104 0 [(11, true)] ∧ ReplayGoal 32625152 0 [(11, false), (27, true)] ∧ True
def H3 : Prop := ReplayGoal 36770304 0 [] ∧ ReplayGoal 33133056 0 [] ∧ ReplayGoal 41069312 0 [(11, true)] ∧ ReplayGoal 36782112 0 [(11, false)] ∧ ReplayGoal 40286976 0 [(11, false), (27, true)] ∧ ReplayGoal 40560672 0 [(11, false), (27, true)] ∧ ReplayGoal 33141504 0 [(11, false)] ∧ ReplayGoal 40560672 0 [(11, true)] ∧ ReplayGoal 33100288 0 [(11, false)] ∧ ReplayGoal 41069312 0 [(11, false), (27, true)] ∧ ReplayGoal 32303360 0 [(11, false), (27, false)] ∧ ReplayGoal 40286976 0 [(11, false), (27, false)] ∧ ReplayGoal 32303360 0 [(11, false), (27, true)] ∧ True
def H4 : Prop := ReplayGoal 32303360 0 [(11, true)] ∧ ReplayGoal 32471104 0 [(11, false)] ∧ ReplayGoal 41013792 0 [(11, false), (27, true)] ∧ ReplayGoal 41013792 0 [(11, false), (27, false)] ∧ ReplayGoal 32625152 0 [(11, true)] ∧ ReplayGoal 41005824 0 [(11, false), (27, false)] ∧ ReplayGoal 33100288 0 [(11, true)] ∧ ReplayGoal 40286976 0 [(11, true)] ∧ ReplayGoal 41069312 0 [(11, false), (27, false)] ∧ ReplayGoal 36782112 0 [(11, true)] ∧ ReplayGoal 40560672 0 [(11, false), (27, false)] ∧ ReplayGoal 32951040 0 [(11, false), (27, false)] ∧ ReplayGoal 33108736 0 [(11, true)] ∧ ReplayGoal 41005824 0 [(11, true)] ∧ ReplayGoal 33108736 0 [(11, false), (27, false)] ∧ ReplayGoal 41013792 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([32303360, 32471104, 32625152, 32951040, 33100288, 33108736, 33133056, 33141504, 36770304, 36782112, 40286976, 40560672, 41005824, 41013792, 41069312] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.1
    · exact h2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.1
    · exact h2.2.2.2.1
    · exact h4.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.1
    · exact h1.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.1
    · exact h2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
