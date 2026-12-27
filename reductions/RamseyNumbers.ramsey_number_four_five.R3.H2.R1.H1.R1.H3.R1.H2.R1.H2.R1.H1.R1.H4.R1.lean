import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := ReplayGoal 23779840 0 [(11, false), (27, false)] ∧ ReplayGoal 15062688 0 [(11, false), (27, false), (43, false), (59, false)] ∧ ReplayGoal 10834432 0 [(11, false), (27, false)] ∧ ReplayGoal 6402816 0 [] ∧ True
def H2 : Prop := ReplayGoal 10834432 0 [(11, true)] ∧ ReplayGoal 24014976 0 [(11, false), (27, true)] ∧ ReplayGoal 16516256 0 [(11, false), (27, true)] ∧ ReplayGoal 24014976 0 [(11, false), (27, false)] ∧ True
def H3 : Prop := ReplayGoal 15061504 0 [(11, true)] ∧ ReplayGoal 16077312 0 [(11, true)] ∧ ReplayGoal 23763456 0 [(11, true)] ∧ ReplayGoal 6466304 0 [(11, false), (27, true)] ∧ True
def H4 : Prop := ReplayGoal 6466304 0 [(11, true), (27, false)] ∧ ReplayGoal 15558944 0 [(11, true)] ∧ ReplayGoal 6466304 0 [(11, true), (27, true)] ∧ ReplayGoal 15028736 0 [(11, true)] ∧ ReplayGoal 15061504 0 [(11, false), (27, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
