import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop := ReplayGoal 161567232 0 [(11, true)] ∧ ReplayGoal 164141568 0 [(11, false), (27, false)] ∧ ReplayGoal 150736240 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 164157952 0 [(11, false), (27, false)] ∧ ReplayGoal 163132161 0 [(11, true), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 150736240 0 [(11, true), (27, true)] ∧ ReplayGoal 163132161 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 155851264 0 [(11, false)] ∧ ReplayGoal 154231040 0 [(11, false), (27, true)] ∧ ReplayGoal 154231040 0 [(11, false), (27, false)] ∧ ReplayGoal 163132160 0 [(11, false), (27, false)] ∧ ReplayGoal 150736240 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 163123712 0 [(11, false)] ∧ ReplayGoal 154231040 0 [(11, true)] ∧ True
def H3 : Prop := ReplayGoal 160961025 0 [(11, true)] ∧ ReplayGoal 161567232 0 [(11, false)] ∧ ReplayGoal 162615808 0 [(11, true)] ∧ ReplayGoal 163132160 0 [(11, true)] ∧ ReplayGoal 164150016 0 [(11, false), (27, false)] ∧ ReplayGoal 163132161 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 153754112 0 [(11, true)] ∧ ReplayGoal 150736240 0 [(11, true), (27, false)] ∧ ReplayGoal 163132161 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 159470080 0 [(11, false)] ∧ ReplayGoal 150736240 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 163132161 0 [(11, true), (27, false)] ∧ ReplayGoal 153754112 0 [(11, false), (27, false)] ∧ ReplayGoal 160961025 0 [(11, false)] ∧ ReplayGoal 164150016 0 [(11, false), (27, true)] ∧ ReplayGoal 164157952 0 [(11, false), (27, true)] ∧ True
def H4 : Prop := ReplayGoal 150733984 0 [(11, false), (27, true)] ∧ ReplayGoal 164157952 0 [(11, true)] ∧ ReplayGoal 153754112 0 [(11, false), (27, true)] ∧ ReplayGoal 150733984 0 [(11, false), (27, false)] ∧ ReplayGoal 155851264 0 [(11, true)] ∧ ReplayGoal 162615808 0 [(11, false), (27, false)] ∧ ReplayGoal 150733984 0 [(11, true)] ∧ ReplayGoal 164141568 0 [(11, false), (27, true)] ∧ ReplayGoal 162615808 0 [(11, false), (27, true)] ∧ ReplayGoal 164150016 0 [(11, true)] ∧ ReplayGoal 163132160 0 [(11, false), (27, true)] ∧ ReplayGoal 159470080 0 [(11, true)] ∧ ReplayGoal 163123712 0 [(11, true)] ∧ ReplayGoal 163132161 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 164141568 0 [(11, true)] ∧ ReplayGoal 150736240 0 [(11, false), (27, false), (43, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([150733984, 150736240, 153754112, 154231040, 155851264, 159470080, 160961025, 161567232, 162615808, 163123712, 163132160, 163132161, 164141568, 164150016, 164157952] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.1
    · exact h4.1
    · exact h4.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.1
    · exact h3.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.1
    · exact h2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.1
    · exact h4.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.1
    · exact h1.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.1
    · exact h4.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
