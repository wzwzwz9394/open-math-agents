import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop := ReplayGoal 82944768 0 [(11, false), (27, true)] ∧ ReplayGoal 104368432 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 87626240 0 [(11, false)] ∧ ReplayGoal 86577664 0 [(11, true)] ∧ True
def H2 : Prop := ReplayGoal 81338464 0 [(11, false), (27, false)] ∧ ReplayGoal 102236172 0 [] ∧ ReplayGoal 82944768 0 [(11, true)] ∧ ReplayGoal 86710784 0 [(11, false), (27, true)] ∧ True
def H3 : Prop := ReplayGoal 86710784 0 [(11, true)] ∧ ReplayGoal 86577664 0 [(11, false)] ∧ ReplayGoal 81338464 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 103230208 0 [(11, true)] ∧ True
def H4 : Prop := ReplayGoal 81084512 0 [(11, true)] ∧ ReplayGoal 97191424 0 [(11, true)] ∧ ReplayGoal 90427904 0 [(11, false), (27, false)] ∧ ReplayGoal 104368432 0 [(11, true), (27, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
