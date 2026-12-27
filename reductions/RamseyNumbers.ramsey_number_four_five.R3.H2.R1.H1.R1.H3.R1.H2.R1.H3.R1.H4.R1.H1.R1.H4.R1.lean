import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1

def H1 : Prop := ReplayGoal 127796308 0 [(11, false), (27, true), (43, true), (59, false)] ∧ True
def H2 : Prop := ReplayGoal 123536672 0 [(11, true)] ∧ True

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2
  exact ⟨h1.1, h2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
