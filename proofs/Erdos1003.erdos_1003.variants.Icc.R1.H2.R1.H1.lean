import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1_H2_R1.H1 := by
  intro f m d _hd hf hsum i hi
  have lower (j : ℕ) (hj : j < m) : d ≤ f j :=
    Nat.le_of_dvd (hf j hj).1 (hf j hj).2
  have split : (∑ j ∈ Finset.range m, f j) =
      m * d + ∑ j ∈ Finset.range m, (f j - d) := by
    calc
      _ = ∑ j ∈ Finset.range m, (d + (f j - d)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (Nat.add_sub_of_le (lower j (Finset.mem_range.mp hj))).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [split, Nat.succ_mul] at hsum
  have bound : f i - d ≤ ∑ j ∈ Finset.range m, (f j - d) :=
    Finset.single_le_sum (f := fun j => f j - d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  have dvd : d ∣ f i - d := Nat.dvd_sub (hf i hi).2 (dvd_refl d)
  have le := lower i hi
  by_contra ne
  have := Nat.le_of_dvd (show 0 < f i - d by omega) dvd
  omega
