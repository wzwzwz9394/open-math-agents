import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop := ReplayGoal 177472672 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 170996480 0 [(11, false), (27, false), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 171004448 0 [(11, false), (27, false), (43, false)] ∧ True
def H3 : Prop := ReplayGoal 203493888 0 [] ∧ True
def H4 : Prop := ReplayGoal 170999840 0 [(11, false)] ∧ ReplayGoal 177472672 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 194031744 0 [(11, false), (27, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h2.1, h3.1, h4.1, h4.2.1, h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
