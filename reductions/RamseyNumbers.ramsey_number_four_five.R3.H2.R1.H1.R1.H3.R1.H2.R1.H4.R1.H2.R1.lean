import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop := ReplayGoal 177472672 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 170996480 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 171004448 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 203493888 0 [] ∧ ReplayGoal 170999840 0 [(11, false)] ∧ ReplayGoal 177472672 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 194031744 0 [(11, false), (27, false)] ∧ True
def H2 : Prop := ReplayGoal 179651744 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 186868896 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 170988032 0 [(11, true)] ∧ ReplayGoal 179651744 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 179639968 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 179655168 0 [(11, false), (27, false)] ∧ ReplayGoal 181455392 0 [(11, true), (27, false)] ∧ ReplayGoal 179651744 0 [(11, true)] ∧ ReplayGoal 194031744 0 [(11, true)] ∧ ReplayGoal 179639968 0 [(11, true), (27, false), (43, false), (59, false)] ∧ ReplayGoal 181455392 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 179655168 0 [(11, false), (27, true)] ∧ ReplayGoal 179639968 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 179639968 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 179651744 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 181455392 0 [(11, false), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 177472672 0 [(11, true)] ∧ ReplayGoal 175509248 0 [(11, true)] ∧ ReplayGoal 175509248 0 [(11, false), (27, false)] ∧ ReplayGoal 171004448 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 177472672 0 [(11, false), (27, true)] ∧ ReplayGoal 175509248 0 [(11, false), (27, true)] ∧ ReplayGoal 170996480 0 [(11, false), (27, true)] ∧ ReplayGoal 171004448 0 [(11, false), (27, true)] ∧ ReplayGoal 179651744 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 180673024 0 [(11, true)] ∧ ReplayGoal 171004448 0 [(11, true)] ∧ ReplayGoal 184606724 0 [(11, false), (27, false)] ∧ ReplayGoal 186868896 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 179655168 0 [(11, true)] ∧ ReplayGoal 186868896 0 [(11, true)] ∧ ReplayGoal 179639968 0 [(11, false), (27, false), (43, true), (59, true)] ∧ True
def H4 : Prop := ReplayGoal 170988032 0 [(11, false), (27, true)] ∧ ReplayGoal 170988032 0 [(11, false), (27, false)] ∧ ReplayGoal 170996480 0 [(11, true)] ∧ ReplayGoal 179639968 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 184606724 0 [(11, true)] ∧ ReplayGoal 194031744 0 [(11, false), (27, true)] ∧ ReplayGoal 180673024 0 [(11, false), (27, true)] ∧ ReplayGoal 170999840 0 [(11, true)] ∧ ReplayGoal 170996480 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 179651744 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 180673024 0 [(11, false), (27, false)] ∧ ReplayGoal 186868896 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 186868896 0 [(11, false), (27, true), (43, false), (59, false)] ∧ ReplayGoal 179651744 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 186868896 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 179639968 0 [(11, true), (27, true)] ∧ ReplayGoal 181455392 0 [(11, true), (27, true)] ∧ ReplayGoal 179639968 0 [(11, true), (27, false), (43, false), (59, true)] ∧ ReplayGoal 179639968 0 [(11, true), (27, false), (43, true)] ∧ ReplayGoal 184606724 0 [(11, false), (27, true)] ∧ ReplayGoal 181455392 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 181455392 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 179639968 0 [(11, false), (27, true), (43, false), (59, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([170988032, 170996480, 170999840, 171004448, 175509248, 177472672, 179639968, 179651744, 179655168, 180673024, 181455392, 184606724, 186868896, 194031744, 203493888] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.1
    · exact h4.1
    · exact h2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h1.2.1
    · exact h3.2.2.2.2.2.2.1
    · exact h4.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h1.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h1.2.2.1
    · exact h3.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h3.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h1.2.2.2.2.2.1
    · exact h3.2.2.2.2.1
    · exact h3.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) (cubeSplit 27 (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf) cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true), (27, false), (43, false), (59, false)], [(11, true), (27, false), (43, false), (59, true)], [(11, true), (27, false), (43, true)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.1
    · exact h2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 (cubeSplit 59 cubeLeaf cubeLeaf) cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false), (59, false)], [(11, false), (27, true), (43, false), (59, true)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.1
    · exact h2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h1.2.2.2.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
