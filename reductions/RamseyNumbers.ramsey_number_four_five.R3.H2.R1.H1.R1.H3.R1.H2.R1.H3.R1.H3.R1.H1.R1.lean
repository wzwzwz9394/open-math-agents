import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop := ReplayGoal 104403456 0 [(11, true)] ∧ ReplayGoal 104403468 0 [(11, true), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 108638988 0 [(11, true), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 112896672 0 [(11, false), (27, false), (43, true), (59, true)] ∧ True
def H4 : Prop := ReplayGoal 110764545 0 [(11, false), (27, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h2.1, h3.1, h4.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
