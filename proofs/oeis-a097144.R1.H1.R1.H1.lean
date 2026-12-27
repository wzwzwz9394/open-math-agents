import OMAReductions.R_oeis_a097144_R1_H1_R1


open OMA.S_oeis_a097144

private lemma chosenPrime_two : chosenPrime 2 = 7 := by
  have h7 : 7 ∈ {p : ℕ | p.Prime ∧ chosenPrime 1 < p ∧ jacobiSym (2 : ℕ) p = 1} := by
    simp only [Set.mem_setOf_eq, chosenPrime]
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  have hle : chosenPrime 2 ≤ 7 := Nat.sInf_le h7
  have hge : 7 ≤ chosenPrime 2 := by
    apply le_csInf ⟨7, h7⟩
    rintro p ⟨hp, hgt, hjac⟩
    change 2 < p at hgt
    by_contra hlt
    have : p ≤ 6 := by omega
    interval_cases p
    · norm_num at hjac
    · norm_num at hp
    · norm_num at hjac
    · norm_num at hp
  omega

private lemma chosenPrime_three : chosenPrime 3 = 11 := by
  have h11 : 11 ∈ {p : ℕ | p.Prime ∧ chosenPrime 2 < p ∧ jacobiSym (3 : ℕ) p = 1} := by
    simp only [Set.mem_setOf_eq, chosenPrime_two]
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  have hle : chosenPrime 3 ≤ 11 := Nat.sInf_le h11
  have hge : 11 ≤ chosenPrime 3 := by
    apply le_csInf ⟨11, h11⟩
    rintro p ⟨hp, hgt, _⟩
    rw [chosenPrime_two] at hgt
    by_contra hlt
    have : p ≤ 10 := by omega
    interval_cases p <;> norm_num at hp
  omega

private lemma mem_chosen_lt12 {p : ℕ} (hlt : p < 12) :
    (p.Prime ∧ p ∈ Set.range chosenPrime) ↔ (p = 2 ∨ p = 7 ∨ p = 11) := by
  constructor
  · rintro ⟨hp, n, rfl⟩
    rcases n with _ | _ | _ | _ | m
    · exact (Nat.not_prime_zero hp).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl chosenPrime_two)
    · exact Or.inr (Or.inr chosenPrime_three)
    · exfalso
      have hgt : chosenPrime 3 < chosenPrime (m + 1 + 1 + 1 + 1) :=
        OMA.R_oeis_a097144_R1.chosen_strict (by omega)
      rw [chosenPrime_three] at hgt
      omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨Nat.prime_two, 1, rfl⟩
    · exact ⟨by norm_num, 2, chosenPrime_two⟩
    · exact ⟨by norm_num, 3, chosenPrime_three⟩

private lemma count_chosen_eq {x : ℕ} (hx : x ≤ 12) : (by
    classical
    exact Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime) x =
      Nat.count (fun p => p = 2 ∨ p = 7 ∨ p = 11) x) := by
  classical
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro p hp
  exact mem_chosen_lt12 ((Finset.mem_range.mp hp).trans_le hx)

private def term12 (p : ℕ) : ℤ :=
  let c : ℕ := if p ≤ 2 then 0 else if p ≤ 7 then 1 else 2
  if p.Prime ∧ (c + 1).sqrt ^ 2 ≠ c + 1 then jacobiSym (c + 1 : ℕ) p else 0

private lemma sqrt2_eq : (2 : ℕ).sqrt = 1 :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))

private lemma sqrt3_eq : (3 : ℕ).sqrt = 1 :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))

private lemma sum12_eval :
    (∑ p ∈ Finset.range 12,
      let c : ℕ := if p ≤ 2 then 0 else if p ≤ 7 then 1 else 2
      if p.Prime ∧ (c + 1).sqrt ^ 2 ≠ c + 1 then jacobiSym (c + 1 : ℕ) p else (0 : ℤ)) = 0 := by
  change (∑ p ∈ Finset.range 12, term12 p) = 0
  have ht0 : term12 0 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht1 : term12 1 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht2 : term12 2 = 0 := by unfold term12; exact if_neg (fun h => h.2 (by simp))
  have ht4 : term12 4 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht6 : term12 6 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht8 : term12 8 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht9 : term12 9 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht10 : term12 10 = 0 := by unfold term12; exact if_neg (fun h => absurd h.1 (by decide))
  have ht3 : term12 3 = -1 := by
    rw [show term12 3 = jacobiSym 2 3 from by unfold term12; exact if_pos ⟨by decide, by norm_num [sqrt2_eq]⟩]
    norm_num
  have ht5 : term12 5 = -1 := by
    rw [show term12 5 = jacobiSym 2 5 from by unfold term12; exact if_pos ⟨by decide, by norm_num [sqrt2_eq]⟩]
    norm_num
  have ht7 : term12 7 = 1 := by
    rw [show term12 7 = jacobiSym 2 7 from by unfold term12; exact if_pos ⟨by decide, by norm_num [sqrt2_eq]⟩]
    norm_num
  have ht11 : term12 11 = 1 := by
    rw [show term12 11 = jacobiSym 3 11 from by unfold term12; exact if_pos ⟨by decide, by norm_num [sqrt3_eq]⟩]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
  norm_num

theorem OMA.solution : OMA.R_oeis_a097144_R1_H1_R1.H1 := by
  classical
  let C := Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)
  have hC12 : C 12 = 3 := by
    dsimp [C]
    rw [count_chosen_eq le_rfl]
    decide
  refine ⟨chosenPrime_two, chosenPrime_three, hC12, ?_⟩
  have hcongr : (∑ p ∈ Finset.range 12,
      if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else (0 : ℤ)) =
      (∑ p ∈ Finset.range 12,
        let c : ℕ := if p ≤ 2 then 0 else if p ≤ 7 then 1 else 2
        if p.Prime ∧ (c + 1).sqrt ^ 2 ≠ c + 1 then jacobiSym (c + 1 : ℕ) p else (0 : ℤ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hlt : p < 12 := Finset.mem_range.mp hp
    have hc1 : C p = Nat.count (fun q => q = 2 ∨ q = 7 ∨ q = 11) p := count_chosen_eq hlt.le
    have hc2 : Nat.count (fun q => q = 2 ∨ q = 7 ∨ q = 11) p =
        (if p ≤ 2 then 0 else if p ≤ 7 then 1 else 2) := by
      interval_cases p <;> decide
    simp only [hc1, hc2]
  rw [hcongr]
  exact sum12_eval

