import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop := ReplayGoal 108638976 0 [(11, true)] ∧ ReplayGoal 110764545 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 106500640 0 [(11, true)] ∧ ReplayGoal 104403488 0 [(11, true)] ∧ True
def H2 : Prop := ReplayGoal 107328256 0 [(11, false), (27, true)] ∧ ReplayGoal 112986272 0 [(11, true)] ∧ ReplayGoal 104403488 0 [(11, false), (27, true)] ∧ ReplayGoal 108638988 0 [(11, false), (27, true), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 108630560 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, true), (43, false), (59, true)] ∧ ReplayGoal 117737728 0 [(11, false)] ∧ ReplayGoal 104403468 0 [(11, true), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 112896672 0 [(11, false), (27, true)] ∧ ReplayGoal 108597792 0 [(11, false), (27, false)] ∧ ReplayGoal 108638988 0 [(11, false), (27, false), (43, false), (59, true)] ∧ ReplayGoal 113019040 0 [(11, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
