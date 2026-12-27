import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop := ReplayGoal 179639968 0 [(11, true), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 170988032 0 [(11, true)] ∧ ReplayGoal 181455392 0 [(11, false), (27, false), (43, false)] ∧ True
def H3 : Prop := ReplayGoal 186868896 0 [(11, false), (27, true), (43, true)] ∧ ReplayGoal 179651744 0 [(11, false), (27, false), (43, false)] ∧ True
def H4 : Prop := ReplayGoal 180673024 0 [(11, false), (27, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h2.1, h2.2.1, h3.1, h3.2.1, h4.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
