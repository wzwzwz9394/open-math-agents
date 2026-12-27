import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-299508.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction mo-299508.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789

open Finset

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro D J neighbors K hsub hdisj
  have h1 : (∑ j ∈ J, (neighbors j).card) * K ≤ ∑ j ∈ J, (K ^ 2 + (neighbors j).offDiag.card) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.offDiag_card]
    set d := (neighbors j).card
    by_cases h : d ≤ K
    · have : d * K ≤ K ^ 2 := by nlinarith
      omega
    · have h1 : K + 1 ≤ d := by omega
      have h2 : d * (K + 1) ≤ d * d := Nat.mul_le_mul_left d h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
  have h2 : ∑ j ∈ J, (neighbors j).offDiag.card ≤ D.card * D.card := by
    have hbi : (J.biUnion (fun j => (neighbors j).offDiag)).card =
        ∑ j ∈ J, (neighbors j).offDiag.card :=
      Finset.card_biUnion (fun j hj j' hj' hne => hdisj j hj j' hj' hne)
    rw [← hbi]
    have hsubD : J.biUnion (fun j => (neighbors j).offDiag) ⊆ D.offDiag := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
      rw [Finset.mem_offDiag] at hxj ⊢
      exact ⟨hsub j hxj.1, hsub j hxj.2.1, hxj.2.2⟩
    calc (J.biUnion (fun j => (neighbors j).offDiag)).card
        ≤ D.offDiag.card := Finset.card_le_card hsubD
      _ = D.card * D.card - D.card := Finset.offDiag_card D
      _ ≤ D.card * D.card := Nat.sub_le _ _
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
  omega
