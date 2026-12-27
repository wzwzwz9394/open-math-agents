import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop := ReplayGoal 150733984 0 [(11, true)] ∧ True
def H2 : Prop := ReplayGoal 163132161 0 [(11, false), (27, true), (43, true)] ∧ True
def H3 : Prop := ReplayGoal 163132161 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 159470080 0 [(11, true)] ∧ True
def H4 : Prop := ReplayGoal 164141568 0 [(11, false), (27, false)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h2.1, h3.1, h3.2.1, h4.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
