import OMAReductions.R_oeis_a109862_R1

open OMA.S_oeis_a109862

private lemma len_digits_eq {p L : ℕ} (h : (Nat.digits 10 p).length = L) :
    tensComplement p = 10 ^ L - p := by
  unfold tensComplement; rw [h]

theorem OMA.solution : OMA.R_oeis_a109862_R1.H1 := by
  have hnot2 : ¬ IsTerm 2 := by
    rintro ⟨_, _, hcomp⟩
    rw [len_digits_eq (L := 1) (by decide)] at hcomp
    norm_num at hcomp
  refine ⟨hnot2, fun p hp => ?_, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 1) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 1) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 1) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 2) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 3) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 3) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 3) (by decide)]; norm_num⟩
    · exact ⟨by norm_num, by decide, by rw [len_digits_eq (L := 3) (by decide)]; norm_num⟩
  · obtain ⟨p, hgt, ht⟩ := hunb (max N 1000) (Nat.le_max_right N 1000)
    exact ⟨p, ht, lt_of_le_of_lt (Nat.le_max_left N 1000) hgt⟩
