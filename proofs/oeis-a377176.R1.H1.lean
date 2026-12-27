import OMAReductions.R_oeis_a377176_R1

open OMA.S_oeis_a377176

private lemma t3 : T 3 := by
  refine ⟨by norm_num, (2 : ZMod 3), by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) (fun q hqp hqd => ?_)
  have : q = 2 := by have := Nat.le_of_dvd (by omega) hqd; have := hqp.two_le; omega
  subst this; decide

private lemma nt2 : ¬ T 2 := by
  rintro ⟨_, u, hu, _⟩
  fin_cases u <;> revert hu <;> decide

private lemma nt5 : ¬ T 5 := by
  rintro ⟨_, u, hu, hord⟩
  have hu1 : u = (1 : ZMod 5) := by fin_cases u <;> first | rfl | (exfalso; revert hu; decide)
  rw [hu1, orderOf_one] at hord
  omega

private lemma nt7 : ¬ T 7 := by
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rintro ⟨_, u, hu, hord⟩
  have hu0 : u = (0 : ZMod 7) := by fin_cases u <;> first | rfl | (exfalso; revert hu; decide)
  rw [hu0, orderOf_zero] at hord
  omega

private lemma t_iff_le7 (p : ℕ) (hp7 : p ≤ 7) : T p ↔ p = 3 := by
  constructor
  · intro ht
    have hp := ht.1
    have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hp
    · norm_num at hp
    · exact absurd ht nt2
    · rfl
    · norm_num at hp
    · exact absurd ht nt5
    · norm_num at hp
    · exact absurd ht nt7
  · rintro rfl; exact t3

theorem OMA.solution : OMA.R_oeis_a377176_R1.H1 := by
  have hset : {p : ℕ | p ≤ 7 ∧ T p} = {3} := by
    ext p
    simp only [Set.mem_setOf, Set.mem_singleton_iff]
    exact ⟨fun ⟨hle, ht⟩ => (t_iff_le7 p hle).mp ht, fun h => by subst h; exact ⟨by omega, t3⟩⟩
  exact ⟨t_iff_le7, by rw [hset, Set.ncard_singleton],
    fun h2 => (Filter.tendsto_add_atTop_iff_nat 8).mp h2⟩
