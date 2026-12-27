import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop := ReplayGoal 204034572 0 [(11, false), (27, true), (43, false), (59, false), (75, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, false), (43, false), (59, false), (75, false)] ∧ ReplayGoal 204034572 0 [(11, true), (27, true)] ∧ ReplayGoal 208032256 0 [(11, false), (27, false)] ∧ ReplayGoal 204034572 0 [(11, false), (27, false), (43, false), (59, true), (75, false)] ∧ ReplayGoal 214221984 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 214754464 0 [(11, false), (27, true), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 214221984 0 [(11, true)] ∧ ReplayGoal 214697120 0 [(11, false), (27, false)] ∧ ReplayGoal 220418560 0 [(11, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, false), (43, false), (59, true), (75, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 204100112 0 [(11, false), (27, false)] ∧ ReplayGoal 204234756 0 [(11, false)] ∧ ReplayGoal 214222256 0 [(11, false), (27, true)] ∧ ReplayGoal 214221984 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 220795392 0 [(11, true)] ∧ ReplayGoal 204100112 0 [(11, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, false), (43, false), (59, false), (75, true)] ∧ ReplayGoal 203631360 0 [(11, false), (27, false)] ∧ ReplayGoal 214697120 0 [(11, true)] ∧ ReplayGoal 214754464 0 [(11, false), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 203819776 0 [(11, false), (27, true)] ∧ ReplayGoal 214754464 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 203819776 0 [(11, false), (27, false)] ∧ ReplayGoal 203631360 0 [(11, true)] ∧ ReplayGoal 220418560 0 [(11, false), (27, false)] ∧ ReplayGoal 220811776 0 [(11, false)] ∧ ReplayGoal 205935104 0 [(11, false)] ∧ ReplayGoal 204034572 0 [(11, true), (27, false), (43, false), (59, true)] ∧ ReplayGoal 203631360 0 [(11, false), (27, true)] ∧ ReplayGoal 208032256 0 [(11, false), (27, true)] ∧ ReplayGoal 204034572 0 [(11, true), (27, false), (43, false), (59, false), (75, false)] ∧ ReplayGoal 214754464 0 [(11, true)] ∧ ReplayGoal 214221984 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 214697120 0 [(11, false), (27, true)] ∧ ReplayGoal 208032256 0 [(11, true)] ∧ ReplayGoal 214222256 0 [(11, false), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 214222256 0 [(11, true)] ∧ ReplayGoal 203819776 0 [(11, true)] ∧ ReplayGoal 203645088 0 [(11, false)] ∧ ReplayGoal 220418560 0 [(11, false), (27, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, true), (43, false), (59, false), (75, false)] ∧ ReplayGoal 204034572 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 220795392 0 [(11, false), (27, true)] ∧ ReplayGoal 204034572 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 214221984 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 205935104 0 [(11, true)] ∧ ReplayGoal 220811776 0 [(11, true)] ∧ ReplayGoal 214754464 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 204234756 0 [(11, true)] ∧ ReplayGoal 203645088 0 [(11, true)] ∧ ReplayGoal 204034572 0 [(11, true), (27, false), (43, false), (59, false), (75, true)] ∧ ReplayGoal 220795392 0 [(11, false), (27, false)] ∧ ReplayGoal 204034572 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 204100112 0 [(11, false), (27, true)] ∧ ReplayGoal 214221984 0 [(11, false), (27, true), (43, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([203631360, 203645088, 203819776, 204034572, 204100112, 204234756, 205935104, 208032256, 214221984, 214222256, 214697120, 214754464, 220418560, 220795392, 220811776] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h4.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.1
    · exact h3.1
    · exact h4.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) (cubeSplit 75 cubeLeaf cubeLeaf)) cubeLeaf) (cubeSplit 43 (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 (cubeSplit 75 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false), (59, false), (75, false)], [(11, false), (27, false), (43, false), (59, false), (75, true)], [(11, false), (27, false), (43, false), (59, true), (75, false)], [(11, false), (27, false), (43, false), (59, true), (75, true)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false), (59, false), (75, false)], [(11, false), (27, true), (43, false), (59, false), (75, true)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false), (59, false), (75, false)], [(11, true), (27, false), (43, false), (59, false), (75, true)], [(11, true), (27, false), (43, false), (59, true)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h2.2.2.2.1
    · exact h2.2.2.2.2.1
    · exact h4.2.2.2.2.1
    · exact h1.1
    · exact h4.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.1
    · exact h4.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.1
    · exact h1.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.1
    · exact h4.2.2.2.1
    · exact h2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
