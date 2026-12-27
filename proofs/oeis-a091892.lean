import OMAStatements.S_oeis_a091892

open OMA.S_oeis_a091892

def badPartition : Nat.Partition 331775 where
  parts := {55295, 48127, 32759, 32751, 32735, 32703, 32639, 32511, 32255}
  parts_pos := by decide
  parts_sum := by norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091892.main) := λ h ↦ by
  obtain ⟨p, -, u⟩ := (h.2 331775 (by decide)).mpr (by tauto)
  have e := (u (Nat.Partition.indiscrete 331775) (by simp)).trans
    (u badPartition (by decide)).symm
  exact absurd (congrArg (·.parts.card) e) (by decide)
