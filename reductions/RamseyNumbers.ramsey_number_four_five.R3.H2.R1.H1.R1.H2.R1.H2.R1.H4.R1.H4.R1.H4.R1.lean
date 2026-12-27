import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop := ReplayGoal 239380228 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 220944496 0 [(11, true), (27, false)] ∧ ReplayGoal 226528000 0 [(11, false)] ∧ ReplayGoal 220928512 0 [(11, false)] ∧ True
def H2 : Prop := ReplayGoal 237383808 0 [(11, false)] ∧ ReplayGoal 237318912 0 [(11, false), (27, true)] ∧ ReplayGoal 237447936 0 [(11, true)] ∧ ReplayGoal 220944496 0 [(11, false), (27, false)] ∧ True
def H3 : Prop := ReplayGoal 237318912 0 [(11, false), (27, false)] ∧ ReplayGoal 237452032 0 [(11, true)] ∧ ReplayGoal 220944496 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 237452160 0 [] ∧ True
def H4 : Prop := ReplayGoal 239380228 0 [(11, true)] ∧ ReplayGoal 226594560 0 [(11, true)] ∧ ReplayGoal 239380228 0 [(11, false), (27, true), (43, true), (59, true)] ∧ ReplayGoal 237318912 0 [(11, true)] ∧ ReplayGoal 220944896 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
