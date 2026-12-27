import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ReplayGoal 45390496 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 53309444 0 [(11, true)] ∧ ReplayGoal 45434016 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 45390496 0 [(11, false), (27, true), (43, false), (59, false), (75, false)] ∧ ReplayGoal 45434016 0 [(11, true), (27, true)] ∧ ReplayGoal 45390496 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 45390496 0 [(11, true), (27, false), (43, false), (59, true)] ∧ True
def H2 : Prop := ReplayGoal 45390496 0 [(11, false), (27, true), (43, false), (59, false), (75, true)] ∧ ReplayGoal 41077280 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 47534592 0 [(11, false)] ∧ ReplayGoal 45691392 0 [(11, false), (27, false)] ∧ ReplayGoal 45434016 0 [(11, true), (27, false), (43, false)] ∧ ReplayGoal 49631744 0 [(11, false), (27, true)] ∧ ReplayGoal 45263520 0 [(11, false), (27, true)] ∧ ReplayGoal 52914432 0 [(11, true)] ∧ ReplayGoal 53755908 0 [] ∧ ReplayGoal 45390496 0 [(11, true), (27, false), (43, false), (59, false)] ∧ ReplayGoal 45390496 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 49918464 0 [(11, false), (27, false)] ∧ ReplayGoal 52914432 0 [(11, false), (27, false)] ∧ ReplayGoal 49631744 0 [(11, true)] ∧ True
def H3 : Prop := ReplayGoal 41077280 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 41077280 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 45390496 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 45691392 0 [(11, false), (27, true)] ∧ ReplayGoal 45691392 0 [(11, true)] ∧ ReplayGoal 41077280 0 [(11, true)] ∧ ReplayGoal 53825696 0 [(11, false), (27, false)] ∧ ReplayGoal 53309444 0 [(11, false)] ∧ ReplayGoal 53825696 0 [(11, false), (27, true)] ∧ ReplayGoal 45434016 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 52914432 0 [(11, false), (27, true)] ∧ ReplayGoal 45437440 0 [(11, false), (27, false)] ∧ ReplayGoal 45437440 0 [(11, false), (27, true)] ∧ ReplayGoal 45434016 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 49918464 0 [(11, true)] ∧ ReplayGoal 49918464 0 [(11, false), (27, true)] ∧ True
def H4 : Prop := ReplayGoal 45263520 0 [(11, true)] ∧ ReplayGoal 45437440 0 [(11, true)] ∧ ReplayGoal 53825696 0 [(11, true)] ∧ ReplayGoal 45263520 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 49631744 0 [(11, false), (27, false)] ∧ ReplayGoal 45390496 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 45263520 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 49664512 0 [(11, true)] ∧ ReplayGoal 45434016 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 45434016 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 47534592 0 [(11, true)] ∧ ReplayGoal 49664512 0 [(11, false), (27, true)] ∧ ReplayGoal 45390496 0 [(11, true), (27, true)] ∧ ReplayGoal 51658756 0 [] ∧ ReplayGoal 49664512 0 [(11, false), (27, false)] ∧ ReplayGoal 45434016 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 41077280 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 45390496 0 [(11, false), (27, true), (43, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([41077280, 45263520, 45390496, 45434016, 45437440, 45691392, 47534592, 49631744, 49664512, 49918464, 51658756, 52914432, 53309444, 53755908, 53825696] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.1
    · exact h3.1
    · exact h2.2.1
    · exact h3.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.1
    · exact h4.2.2.2.1
    · exact h2.2.2.2.2.2.2.1
    · exact h4.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false), (75, false)], [(11, false), (27, true), (43, false), (59, false), (75, true)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false), (59, false)], [(11, true), (27, false), (43, false), (59, true)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.1
    · exact h4.2.2.2.2.2.1
    · exact h1.2.2.2.1
    · exact h2.1
    · exact h1.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.2.1
    · exact h1.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
    · exact h2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.1
    · exact h3.2.2.2.1
    · exact h3.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.1
    · exact h2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.2.1
    · exact h1.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
