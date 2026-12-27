import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop := ReplayGoal 80945728 0 [(11, false), (27, false)] ∧ ReplayGoal 74858768 0 [(11, true), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 57470980 0 [(11, false), (27, true)] ∧ ReplayGoal 57985312 0 [(11, false), (27, false), (43, true), (59, false)] ∧ True
def H3 : Prop := ReplayGoal 57985312 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 74858768 0 [(11, false), (27, false), (43, false)] ∧ True
def H4 : Prop := ReplayGoal 57985312 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 61829121 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1, h4.1, h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
