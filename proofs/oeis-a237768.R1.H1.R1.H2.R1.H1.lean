import OMAReductions.R_oeis_a237768_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a237768_R1_H1_R1_H2_R1.H1 := by
  intro a b hab hnp
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    have hstep : Nat.primeCounting (k + 1) = Nat.primeCounting k := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hnp (k + 1) (by omega) le_rfl]
    rw [hstep]
    exact ih (fun t ht hle => hnp t ht (Nat.le_succ_of_le hle))
