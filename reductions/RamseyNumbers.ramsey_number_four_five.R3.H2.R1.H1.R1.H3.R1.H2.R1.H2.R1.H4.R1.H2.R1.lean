import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop := ReplayGoal 45390496 0 [(11, false), (27, true), (43, false), (59, false), (75, true)] ∧ ReplayGoal 41077280 0 [(11, false), (27, true), (43, true)] ∧ True
def H2 : Prop := ReplayGoal 47534592 0 [(11, false)] ∧ ReplayGoal 45691392 0 [(11, false), (27, false)] ∧ ReplayGoal 45434016 0 [(11, true), (27, false), (43, false)] ∧ ReplayGoal 49631744 0 [(11, false), (27, true)] ∧ True
def H3 : Prop := ReplayGoal 45263520 0 [(11, false), (27, true)] ∧ ReplayGoal 52914432 0 [(11, true)] ∧ ReplayGoal 53755908 0 [] ∧ ReplayGoal 45390496 0 [(11, true), (27, false), (43, false), (59, false)] ∧ True
def H4 : Prop := ReplayGoal 45390496 0 [(11, false), (27, false), (43, false)] ∧ ReplayGoal 49918464 0 [(11, false), (27, false)] ∧ ReplayGoal 52914432 0 [(11, false), (27, false)] ∧ ReplayGoal 49631744 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
