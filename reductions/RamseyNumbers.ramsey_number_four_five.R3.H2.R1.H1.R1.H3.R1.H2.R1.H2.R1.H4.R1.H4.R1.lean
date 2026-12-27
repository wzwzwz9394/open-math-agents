import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop := ReplayGoal 45263520 0 [(11, true)] ∧ ReplayGoal 45437440 0 [(11, true)] ∧ ReplayGoal 53825696 0 [(11, true)] ∧ ReplayGoal 45263520 0 [(11, false), (27, false), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 49631744 0 [(11, false), (27, false)] ∧ ReplayGoal 45390496 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 45263520 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 49664512 0 [(11, true)] ∧ ReplayGoal 45434016 0 [(11, true), (27, false), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 45434016 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 47534592 0 [(11, true)] ∧ ReplayGoal 49664512 0 [(11, false), (27, true)] ∧ ReplayGoal 45390496 0 [(11, true), (27, true)] ∧ ReplayGoal 51658756 0 [] ∧ True
def H4 : Prop := ReplayGoal 49664512 0 [(11, false), (27, false)] ∧ ReplayGoal 45434016 0 [(11, false), (27, false), (43, true), (59, true)] ∧ ReplayGoal 41077280 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 45390496 0 [(11, false), (27, true), (43, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
