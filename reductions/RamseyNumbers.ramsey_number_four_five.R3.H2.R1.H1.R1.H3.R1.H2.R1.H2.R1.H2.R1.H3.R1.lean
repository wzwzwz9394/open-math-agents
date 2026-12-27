import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := ReplayGoal 28905984 0 [(11, false)] ∧ ReplayGoal 31576576 0 [(11, false)] ∧ ReplayGoal 27743872 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 32094976 0 [(11, false), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 28914432 0 [(11, false), (27, true)] ∧ ReplayGoal 27743872 0 [(11, false), (27, false), (43, true)] ∧ ReplayGoal 29479424 0 [(11, false)] ∧ ReplayGoal 31965120 0 [(11, true)] ∧ True
def H3 : Prop := ReplayGoal 28914433 0 [(11, false), (27, false), (43, true), (59, false)] ∧ ReplayGoal 28914432 0 [(11, false), (27, false)] ∧ ReplayGoal 31003136 0 [] ∧ ReplayGoal 32094976 0 [(11, false), (27, false)] ∧ True
def H4 : Prop := ReplayGoal 28969472 0 [(11, true)] ∧ ReplayGoal 27743872 0 [(11, true), (27, false)] ∧ ReplayGoal 28969472 0 [(11, false), (27, false)] ∧ ReplayGoal 31011584 0 [] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
