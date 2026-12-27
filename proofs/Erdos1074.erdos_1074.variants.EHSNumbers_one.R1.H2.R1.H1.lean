import OMAReductions.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1_H2_R1

open Filter Finset

private lemma sieveRatio (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (1 + ∑ p ∈ s, (1 : ℝ) / p) * (Nat.totient (∏ p ∈ s, p) : ℝ) ≤
      ((∏ p ∈ s, p : ℕ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes h (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [sum_insert hp, prod_insert hp, Nat.totient_mul hc, Nat.totient_prime h,
      Nat.cast_mul, Nat.cast_sub h.one_le, Nat.cast_one, Nat.cast_mul]
    have hp' : (0 : ℝ) < p := by exact_mod_cast h.pos
    have he : (1 : ℝ) / p * p = 1 := div_mul_cancel₀ _ hp'.ne'
    have ha : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ht) hp'.le)
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [show 0 ≤ (1 : ℝ) / p by positivity]

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1_H2_R1.H1 := by
  intro K
  classical
  obtain ⟨s, hs, hsum⟩ : ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p) ∧
      (3 * K : ℝ) ≤ ∑ p ∈ s, (1 : ℝ) / p := by
    by_contra! bad
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (c := 3 * (K : ℝ) + 1)
    · intro i
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    intro t
    rw [Finset.sum_indicator_eq_sum_filter]
    let u := t.filter (fun p => p.Prime)
    have b := bad (u.erase 2) (by
      intro p hp
      obtain ⟨hne, hu⟩ := mem_erase.mp hp
      have h := (mem_filter.mp hu).2
      exact ⟨h, lt_of_le_of_ne h.two_le (Ne.symm hne)⟩)
    change ∑ p ∈ u, (1 : ℝ) / p ≤ _
    by_cases h : 2 ∈ u
    · rw [← add_sum_erase u _ h]
      norm_num only [Nat.cast_ofNat]
      linarith
    · rw [erase_eq_of_notMem h] at b
      linarith
  refine ⟨s, hs, ?_⟩
  let a := ∏ p ∈ s, p
  have ha : 0 < a := prod_pos fun p hp => (hs p hp).1.pos
  have hratio : 3 * K * a.totient ≤ a := by
    have h := sieveRatio s (fun p hp => (hs p hp).1)
    have b : (3 * (K : ℝ)) * a.totient ≤ (a : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : 3 * (K : ℝ) ≤
        1 + ∑ p ∈ s, (1 : ℝ) / p) (by positivity)) h
    exact_mod_cast b
  filter_upwards [eventually_ge_atTop a] with n hn
  let t := (Ico 0 n).filter fun m => a.Coprime m
  have ht : t.card ≤ a.totient * (n / a + 1) := by
    simpa [t] using Nat.Ico_filter_coprime_le 0 n ha.ne'
  have cover : {m : ℕ | m < n ∧ (m = 0 ∨ ∀ q ∈ s, ¬ q ∣ m)} ⊆
      (↑(insert 0 t) : Set ℕ) := by
    rintro m ⟨hm, rfl | h⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, hm⟩,
      Nat.coprime_prod_left_iff.mpr fun q hq =>
        (hs q hq).1.coprime_iff_not_dvd.mpr (h q hq)⟩)
  apply le_trans (Nat.mul_le_mul_left K (Set.ncard_le_ncard cover))
  rw [Set.ncard_coe_finset]
  apply le_trans (Nat.mul_le_mul_left K ((card_insert_le _ _).trans (Nat.add_le_add_right ht 1)))
  have hk := (Nat.le_mul_of_pos_right (3 * K) (Nat.totient_pos.mpr ha)).trans hratio
  have hd := (Nat.mul_le_mul_right (n / a) hratio).trans (Nat.mul_div_le n a)
  simp only [mul_add, mul_one, mul_assoc] at hd hratio ⊢
  omega
