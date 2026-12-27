import OMAReductions.R_mo_222130_R1_H1_R1


private lemma ge_two_of_rad_lt {m b : ℕ} (_hm : 1 ≤ m) (hb0 : 0 < b)
    (hlt : ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m) : 2 ≤ b := by
  by_contra hlt2
  have hb1 : b = 1 := by omega
  subst hb1
  have hpf2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  rw [show (1 + 1 : ℕ) = 2 from rfl, hpf2] at hlt
  simp only [Finset.prod_singleton, id_eq] at hlt
  have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  omega

theorem OMA.solution : OMA.R_mo_222130_R1_H1_R1.H1 := by
  refine ⟨fun m b hm hb0 hlt => ge_two_of_rad_lt hm hb0 hlt, ?_⟩
  intro m hm
  ext b
  simp only [Set.mem_setOf_eq, Finset.subset_empty, Set.mem_empty_iff_false, iff_false, not_and]
  intro hb0 hpf0 hlt
  have hb2 : 2 ≤ b := ge_two_of_rad_lt hm hb0 hlt
  have hmem : b.minFac ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd b, by omega⟩
  rw [hpf0] at hmem
  simp at hmem
