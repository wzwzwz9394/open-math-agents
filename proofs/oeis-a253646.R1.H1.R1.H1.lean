import OMAReductions.R_oeis_a253646_R1_H1_R1


open OMA.S_oeis_a253646

private lemma mod10_mem_digits {m : ℕ} (hm : 0 < m) : m % 10 ∈ Nat.digits 10 m := by
  rw [Nat.digits_def' (by decide : 1 < 10) hm]
  exact List.mem_cons_self

private lemma tens_mem_digits {m : ℕ} (hm : 10 ≤ m) : (m / 10) % 10 ∈ Nat.digits 10 m := by
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m)]
  exact List.mem_cons_of_mem _ (mod10_mem_digits (by omega))

private lemma hundreds_mem_digits {m : ℕ} (hm : 100 ≤ m) : (m / 100) % 10 ∈ Nat.digits 10 m := by
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m)]
  apply List.mem_cons_of_mem
  have hdiv : (m / 10 / 10) = m / 100 := Nat.div_div_eq_div_mul m 10 10
  rw [← hdiv]
  exact tens_mem_digits (by omega)

private lemma even_five_sq_add (q : ℕ) : (5 * q ^ 2 + q) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
    rcases this with ⟨t, rfl⟩
    have : 5 * (2 * t) ^ 2 + 2 * t = 2 * (10 * t ^ 2 + t) := by ring
    omega
  · have : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
    rcases this with ⟨t, rfl⟩
    have : 5 * (2 * t + 1) ^ 2 + (2 * t + 1) = 2 * (10 * t ^ 2 + 11 * t + 3) := by ring
    omega

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨_, hp⟩ k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [Zeroless]
    · exact hp k (by omega) hk
  · intro n hn100 hz
    have hz1 : Zeroless n := by simpa using hz 1 (by decide)
    have hz2 : Zeroless (n ^ 2) := hz 2 (by decide)
    have hd0 : 1 ≤ n % 10 := by
      by_contra h0
      have heq : n % 10 = 0 := by omega
      exact hz1.2 (heq ▸ mod10_mem_digits (by omega))
    have hd1 : 1 ≤ (n / 10) % 10 := by
      by_contra h0
      have heq : (n / 10) % 10 = 0 := by omega
      exact hz1.2 (heq ▸ tens_mem_digits (by omega))
    have hnsq100 : 100 ≤ n ^ 2 := by nlinarith
    refine ⟨hd0, hd1, ?_, ?_⟩
    · intro h5
      have hq : n = 50 * (n / 50) + 5 := by omega
      set q := n / 50
      have hev := even_five_sq_add q
      have ht : ∃ t, 5 * q ^ 2 + q = 2 * t := ⟨(5 * q ^ 2 + q) / 2, by omega⟩
      rcases ht with ⟨t, ht_eq⟩
      have hsq : n ^ 2 = 1000 * t + 25 := by
        calc
          n ^ 2 = (50 * q + 5) ^ 2 := by rw [← hq]
          _ = 500 * (5 * q ^ 2 + q) + 25 := by ring
          _ = 1000 * t + 25 := by rw [ht_eq]; ring
      have hh0 : (n ^ 2 / 100) % 10 = 0 := by omega
      exact hz2.2 (hh0 ▸ hundreds_mem_digits hnsq100)
    · intro h45
      have hq : n = 50 * (n / 50) + 45 := by omega
      set q := n / 50
      have hev := even_five_sq_add q
      have ht : ∃ t, 5 * q ^ 2 + q = 2 * t := ⟨(5 * q ^ 2 + q) / 2, by omega⟩
      rcases ht with ⟨t, ht_eq⟩
      have hsq : n ^ 2 = 1000 * (t + 4 * q + 2) + 25 := by
        calc
          n ^ 2 = (50 * q + 45) ^ 2 := by rw [← hq]
          _ = 500 * (5 * q ^ 2 + q) + 4000 * q + 2025 := by ring
          _ = 1000 * (t + 4 * q + 2) + 25 := by rw [ht_eq]; ring
      have hh0 : (n ^ 2 / 100) % 10 = 0 := by omega
      exact hz2.2 (hh0 ▸ hundreds_mem_digits hnsq100)

