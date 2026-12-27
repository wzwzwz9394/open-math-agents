import OMAReductions.R_oeis_a210528_R1

open OMA.S_oeis_a210528

private lemma geom2_subset_sum : ∀ (m k : ℕ), k ≤ 2 ^ (m + 1) - 1 →
    ∃ s : Finset ℕ, (∀ d ∈ s, ∃ i ≤ m, d = 2 ^ i) ∧ ∑ d ∈ s, d = k
  | 0, k, hk => by
    have hkc : k = 0 ∨ k = 1 := by omega
    rcases hkc with rfl | rfl
    · exact ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    · exact ⟨{1}, fun d hd => ⟨0, le_rfl, Finset.mem_singleton.mp hd⟩, by simp⟩
  | m + 1, k, hk => by
    have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
    by_cases hlt : k ≤ 2 ^ (m + 1) - 1
    · obtain ⟨s, hs_sub, hs_sum⟩ := geom2_subset_sum m k hlt
      exact ⟨s, fun d hd => by obtain ⟨i, hi, heq⟩ := hs_sub d hd; exact ⟨i, by omega, heq⟩, hs_sum⟩
    · have hrem : k - 2 ^ (m + 1) ≤ 2 ^ (m + 1) - 1 := by
        have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
        omega
      obtain ⟨s, hs_sub, hs_sum⟩ := geom2_subset_sum m (k - 2 ^ (m + 1)) hrem
      have hnot : 2 ^ (m + 1) ∉ s := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hs_sub _ hmem
        have hlt_p : 2 ^ i < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      refine ⟨insert (2 ^ (m + 1)) s, fun d hd => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hds
        · exact ⟨m + 1, le_rfl, rfl⟩
        · obtain ⟨i, hi, heq⟩ := hs_sub d hds; exact ⟨i, by omega, heq⟩
      · rw [Finset.sum_insert hnot, hs_sum]; omega

private lemma sum_divisors_pow2 : ∀ m : ℕ, ∑ d ∈ (2 ^ m).divisors, d = 2 ^ (m + 1) - 1
  | 0 => by decide
  | m + 1 => by
    rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 2), Finset.sum_map]
    change ∑ i ∈ Finset.range (m + 1 + 1), 2 ^ i = 2 ^ (m + 1 + 1) - 1
    have ih := sum_divisors_pow2 m
    rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 2), Finset.sum_map] at ih
    change ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 at ih
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
    have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    omega

private lemma practical_pow2 (m : ℕ) : Practical (2 ^ m) := by
  refine ⟨Nat.pos_of_ne_zero (by positivity), fun k hk => ?_⟩
  rw [sum_divisors_pow2 m] at hk
  obtain ⟨s, hs_sub, hs_sum⟩ := geom2_subset_sum m k hk
  refine ⟨s, fun d hd => ?_, hs_sum⟩
  obtain ⟨i, hi, rfl⟩ := hs_sub d hd
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 hi, by positivity⟩

theorem OMA.solution : OMA.R_oeis_a210528_R1.H1 := by
  refine ⟨practical_pow2, fun r => ?_⟩
  unfold a
  have hfin : {t : ℕ × ℕ | P (2 ^ r) t.1 t.2}.Finite := by
    set B := 2 * 2 ^ r + 1
    refine ((Finset.range B ×ˢ Finset.range B).finite_toSet).subset (fun ⟨p, q⟩ hpq => ?_)
    have hsum : p + q = 2 * 2 ^ r := (show P (2 ^ r) p q from hpq).1
    simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  refine Set.Nonempty.ncard_pos hfin ⟨(2 ^ r, 2 ^ r), ?_⟩
  have h6 : (2 ^ r) ^ 6 + (2 ^ r) ^ 6 = 2 ^ (6 * r + 1) := by
    have hp : (2 ^ r) ^ 6 = 2 ^ (6 * r) := by rw [← pow_mul, mul_comm]
    rw [hp, pow_succ]; ring
  exact ⟨by ring, le_rfl, practical_pow2 r, practical_pow2 r, h6 ▸ practical_pow2 (6 * r + 1)⟩
