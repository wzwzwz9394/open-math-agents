import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1

/-!
The three admissible residues 19, 34, and 37 modulo 39 use explicit unit-fraction triples
coming from the identity of Thomas F. Bloom and Christian Elsholtz,
Egyptian fractions, Nieuw Archief voor Wiskunde 5/23 (2022), p. 239.
https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf
-/

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p hp h24 _ _ h13
  rcases h13 with h | h | h | h
  · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 39 * k + 19 := ⟨p / 39, by omega⟩
    refine ⟨10 * k + 5, 10 * (39 * k + 19), 10 * (2 * k + 1) * (39 * k + 19), by omega, by omega,
      by nlinarith [(by omega : 1 ≤ k)], ?_⟩
    push_cast; field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, p = 39 * k + 34 := ⟨p / 39, by omega⟩
    rcases lt_or_ge k 4 with hk | hk
    · obtain rfl : k = 1 := by omega
      exact ⟨20, 292, 730, by omega, by omega, by omega, by norm_num⟩
    · refine ⟨10 * (k + 1), 10 * (39 * k + 34), 2 * (k + 1) * (39 * k + 34), by omega, by omega,
        by nlinarith [(by omega : 5 ≤ k)], ?_⟩
      push_cast; field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, p = 39 * k + 37 := ⟨p / 39, by omega⟩
    refine ⟨10 * (k + 1), 10 * (39 * k + 37), 5 * (k + 1) * (39 * k + 37), by omega, by omega,
      by nlinarith [(by omega : 2 ≤ k)], ?_⟩
    push_cast; field_simp; ring
