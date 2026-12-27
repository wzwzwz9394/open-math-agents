import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ReplayGoal 28969472 0 [(11, false), (27, true)] ∧ ReplayGoal 28905984 0 [(11, true)] ∧ ReplayGoal 29923840 0 [(11, true)] ∧ ReplayGoal 28914433 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 27743872 0 [(11, true), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 28914432 0 [(11, true)] ∧ ReplayGoal 31965120 0 [(11, false), (27, true)] ∧ ReplayGoal 27743872 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 28914433 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 31969024 0 [(11, false), (27, false)] ∧ True
def H3 : Prop := ReplayGoal 28905984 0 [(11, false)] ∧ ReplayGoal 31576576 0 [(11, false)] ∧ ReplayGoal 27743872 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 32094976 0 [(11, false), (27, true)] ∧ ReplayGoal 28914432 0 [(11, false), (27, true)] ∧ ReplayGoal 27743872 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 29479424 0 [(11, false)] ∧ ReplayGoal 31965120 0 [(11, true)] ∧ ReplayGoal 28914433 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 28914432 0 [(11, false), (27, false)] ∧ ReplayGoal 31003136 0 [] ∧ ReplayGoal 32094976 0 [(11, false), (27, false)] ∧ ReplayGoal 28969472 0 [(11, true)] ∧ ReplayGoal 27743872 0 [(11, true), (27, false)] ∧ ReplayGoal 28969472 0 [(11, false), (27, false)] ∧ ReplayGoal 31011584 0 [] ∧ True
def H4 : Prop := ReplayGoal 32094976 0 [(11, true)] ∧ ReplayGoal 31969024 0 [(11, false), (27, true)] ∧ ReplayGoal 28914433 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 30629952 0 [(11, true)] ∧ ReplayGoal 28914433 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 31969024 0 [(11, true)] ∧ ReplayGoal 30629952 0 [(11, false), (27, true)] ∧ ReplayGoal 28914433 0 [(11, true)] ∧ ReplayGoal 29923840 0 [(11, false), (27, true)] ∧ ReplayGoal 29479424 0 [(11, true)] ∧ ReplayGoal 25845761 0 [] ∧ ReplayGoal 31576576 0 [(11, true)] ∧ ReplayGoal 29923840 0 [(11, false), (27, false)] ∧ ReplayGoal 27743872 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 31965120 0 [(11, false), (27, false)] ∧ ReplayGoal 30629952 0 [(11, false), (27, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro a ha
  change a ∈ ([25845761, 27743872, 28905984, 28914432, 28914433, 28969472, 29479424, 29923840, 30629952, 31003136, 31011584, 31576576, 31965120, 31969024, 32094976] : List Nat) at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf cubeLeaf) (cubeSplit 43 cubeLeaf cubeLeaf)) (cubeSplit 27 cubeLeaf cubeLeaf))
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true), (27, false)], [(11, true), (27, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.2.1
    · exact h3.2.2.1
    · exact h2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.1
    · exact h1.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.2.1
    · exact h2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 (cubeSplit 43 cubeLeaf (cubeSplit 59 cubeLeaf cubeLeaf)) (cubeSplit 43 cubeLeaf cubeLeaf)) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false), (43, false)], [(11, false), (27, false), (43, true), (59, false)], [(11, false), (27, false), (43, true), (59, true)], [(11, false), (27, true), (43, false)], [(11, false), (27, true), (43, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h4.2.2.2.2.1
    · exact h3.2.2.2.2.2.2.2.2.1
    · exact h2.2.2.2.1
    · exact h4.2.2.1
    · exact h1.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h1.1
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.1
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
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h4.2.2.2.2.2.2.1
    · exact h4.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) cubeLeaf
    intro cube hc
    change cube ∈ [[]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 cubeLeaf cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h3.2.1
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h2.2.1
    · exact h3.2.2.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h2.2.2.2.2.1
    · exact h4.2.1
    · exact h4.2.2.2.2.2.1
  · apply coverFixed (row := 0) (cubeSplit 11 (cubeSplit 27 cubeLeaf cubeLeaf) cubeLeaf)
    intro cube hc
    change cube ∈ [[(11, false), (27, false)], [(11, false), (27, true)], [(11, true)]] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h3.2.2.2.1
    · exact h4.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
