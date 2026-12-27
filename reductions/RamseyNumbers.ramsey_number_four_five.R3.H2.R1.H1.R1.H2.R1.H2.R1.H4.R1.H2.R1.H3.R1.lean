import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

open private ReplayGoal coverFixed cubeLeaf cubeSplit from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop := ReplayGoal 184606724 0 [(11, false)] ∧ ReplayGoal 170988032 0 [(11, false)] ∧ ReplayGoal 179639968 0 [(11, false), (27, false)] ∧ ReplayGoal 181455392 0 [(11, false), (27, true)] ∧ True
def H2 : Prop := ReplayGoal 179655168 0 [(11, true)] ∧ ReplayGoal 171004448 0 [(11, false), (27, false)] ∧ ReplayGoal 179639968 0 [(11, false), (27, true)] ∧ ReplayGoal 186868896 0 [(11, true)] ∧ True
def H3 : Prop := ReplayGoal 170999840 0 [(11, false)] ∧ ReplayGoal 181455392 0 [(11, true)] ∧ ReplayGoal 186868896 0 [(11, false), (27, true), (43, false)] ∧ ReplayGoal 184606724 0 [(11, true)] ∧ True
def H4 : Prop := ReplayGoal 194031744 0 [(11, true)] ∧ ReplayGoal 186868896 0 [(11, false), (27, false)] ∧ ReplayGoal 179639968 0 [(11, true), (27, false)] ∧ ReplayGoal 177472672 0 [(11, true)] ∧ True

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
