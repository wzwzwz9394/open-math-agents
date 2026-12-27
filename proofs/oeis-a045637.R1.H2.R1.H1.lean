import OMAReductions.R_oeis_a045637_R1_H2_R1


open Finset

private lemma not_isPrimePow_of_two_and_odd {k u : ℕ} (h2 : 2 ∣ k) (hu1 : 1 < u)
    (huodd : u % 2 = 1) (hu : u ∣ k) : ¬ IsPrimePow k := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, e, hp, _, hpe⟩
  have hq : u.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_u : u.minFac ∣ u := Nat.minFac_dvd u
  have hq_odd : u.minFac ≠ 2 := by
    intro h2q
    have : 2 ∣ u := h2q ▸ hq_dvd_u
    omega
  have hp2 : p = 2 := by
    have hd : 2 ∣ p ^ e := hpe ▸ h2
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
  subst hp2
  have hqd : u.minFac ∣ 2 ^ e := hpe ▸ (hq_dvd_u.trans hu)
  have hq2 : u.minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
  exact hq_odd hq2

theorem OMA.solution : OMA.R_oeis_a045637_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn4 hmod
    have hm : ∃ m : ℕ, n = 2 * m ∧ 2 ≤ m := ⟨n / 2, by omega, by omega⟩
    rcases hm with ⟨m, rfl, hm2⟩
    have h2dvd : 2 ∣ (2 * m) ^ 2 + 4 := ⟨2 * m ^ 2 + 2, by ring⟩
    by_cases hmev : m % 2 = 0
    · refine not_isPrimePow_of_two_and_odd h2dvd (u := m ^ 2 + 1) (by nlinarith) ?_ ⟨4, by ring⟩
      have : ∃ t : ℕ, m = 2 * t := ⟨m / 2, by omega⟩
      rcases this with ⟨t, rfl⟩
      have : (2 * t) ^ 2 + 1 = 4 * t ^ 2 + 1 := by ring
      omega
    · have : ∃ t : ℕ, m = 2 * t + 1 ∧ 1 ≤ t := ⟨m / 2, by omega, by omega⟩
      rcases this with ⟨t, rfl, ht1⟩
      refine not_isPrimePow_of_two_and_odd h2dvd (u := 2 * t ^ 2 + 2 * t + 1) (by nlinarith)
        (by omega) ⟨8, by ring⟩
  · intro j
    apply prod_congr rfl
    intro i hi
    have hp : (i + 2).Prime := (mem_filter.mp hi).2
    haveI : NeZero (i + 2) := ⟨by omega⟩
    rw [OMA.R_oeis_a045637_R1.local_count (i + 2) hp]

