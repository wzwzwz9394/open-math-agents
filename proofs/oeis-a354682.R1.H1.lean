import OMAReductions.R_oeis_a354682_R1

open OMA.S_oeis_a354682

private lemma np_2_3 : IsNextPrime 2 3 := ⟨by norm_num, by omega, fun c h1 h2 => by omega⟩
private lemma np_3_5 : IsNextPrime 3 5 := ⟨by norm_num, by omega, fun c h1 h2 => by rw [show c = 4 by omega]; norm_num⟩
private lemma np_5_7 : IsNextPrime 5 7 := ⟨by norm_num, by omega, fun c h1 h2 => by rw [show c = 6 by omega]; norm_num⟩

private lemma np_23_29 : IsNextPrime 23 29 := ⟨by norm_num, by omega, fun c h1 h2 => by
  have hc : c = 24 ∨ c = 25 ∨ c = 26 ∨ c = 27 ∨ c = 28 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num⟩

private lemma np_13_17 : IsNextPrime 13 17 := ⟨by norm_num, by omega, fun c h1 h2 => by
  have hc : c = 14 ∨ c = 15 ∨ c = 16 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num⟩

private lemma np_661_673 : IsNextPrime 661 673 := ⟨by norm_num, by omega, fun c h1 h2 => by
  have hc : c = 662 ∨ c = 663 ∨ c = 664 ∨ c = 665 ∨ c = 666 ∨ c = 667 ∨
      c = 668 ∨ c = 669 ∨ c = 670 ∨ c = 671 ∨ c = 672 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num⟩

theorem OMA.solution : OMA.R_oeis_a354682_R1.H1 := by
  have h6 : 6 ∈ a354682Set := ⟨⟨5, 7, by norm_num, np_5_7, by omega⟩, ⟨2, 3, by norm_num, np_2_3, rfl⟩⟩
  have h15 : 15 ∈ a354682Set := ⟨⟨13, 17, by norm_num, np_13_17, by omega⟩, ⟨3, 5, by norm_num, np_3_5, rfl⟩⟩
  have h667 : 667 ∈ a354682Set := ⟨⟨661, 673, by norm_num, np_661_673, by omega⟩, ⟨23, 29, by norm_num, np_23_29, rfl⟩⟩
  refine ⟨fun m hm => ?_, ⟨h6, h15, h667⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · constructor
    · rintro ⟨k, hk⟩
      rcases hm with ⟨_, s, t, hs, ⟨ht, hst, hnone⟩, rfl⟩
      have hd2 : 2 ∣ s * t := ⟨k, by omega⟩
      rcases (by norm_num : Nat.Prime 2).dvd_mul.mp hd2 with h2s | h2t
      · have hs2 : s = 2 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hs).mp h2s).symm
        subst hs2
        have ht3 : t = 3 := by
          by_contra hne3
          exact hnone 3 (by omega) (by have := ht.two_le; omega) (by norm_num)
        subst ht3; rfl
      · have ht2 : t = 2 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) ht).mp h2t).symm
        have := hs.two_le; omega
    · rintro rfl; exact ⟨3, rfl⟩
  · obtain ⟨m, hgt, _, hmS⟩ := hunb (max N 667) (Nat.le_max_right N 667)
    exact ⟨m, hmS, lt_of_le_of_lt (Nat.le_max_left N 667) hgt⟩
