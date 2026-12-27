import OMAReductions.R_oeis_a236467_R1

open OMA.S_oeis_a236467

private lemma prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k - 1) : prime k = p := by
  unfold prime
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma twin_mod6 (p : ℕ) (hp : p.Prime) (hp2 : (p + 2).Prime) : p = 3 ∨ p % 6 = 5 := by
  have hge2 := hp.two_le
  have hp_ne2 : p ≠ 2 := by rintro rfl; norm_num at hp2
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  · right
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    have hnot3_1 : ¬ (3 ∣ p) := fun hd => by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hnot3_2 : ¬ (3 ∣ p + 2) := fun hd => by rcases hp2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    by_contra hne5
    have hc : p % 6 = 1 ∨ p % 6 = 3 := by omega
    rcases hc with h1 | h3
    · exact hnot3_2 ⟨(p + 2) / 3, by omega⟩
    · exact hnot3_1 ⟨p / 3, by omega⟩

theorem OMA.solution : OMA.R_oeis_a236467_R1.H1 := by
  have pr3 : prime 3 = 5 := prime_at (by norm_num) (by decide)
  have pr5 : prime 5 = 11 := prime_at (by norm_num) (by decide)
  have pr11 : prime 11 = 31 := prime_at (by norm_num) (by decide)
  refine ⟨twin_mod6, ⟨by rw [pr3]; norm_num, by rw [pr11]; norm_num, by rw [pr5]; norm_num⟩,
    fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  obtain ⟨k, hgt, h1, h2, h3⟩ := hunb (max N 3) (Nat.le_max_right N 3)
  have hNk : N < k := lt_of_le_of_lt (Nat.le_max_left N 3) hgt
  exact ⟨6 * k + 5, ⟨h1, by convert h2 using 1, h3⟩, by omega⟩
