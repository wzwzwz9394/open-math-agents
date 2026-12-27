import OMAReductions.R_oeis_a077361_R1

open OMA.S_oeis_a077361

private lemma a_ne_zero_iff (n : ℕ) (hn3 : 3 ≤ n) : a n ≠ 0 ↔ ∃ p : ℕ, Good n p := by
  unfold a
  rw [if_neg (by omega)]
  constructor
  · intro hne
    by_contra hemp
    have hset : {p : ℕ | Good n p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun p hp => hemp ⟨p, hp⟩)
    rw [hset, Nat.sInf_empty] at hne
    exact hne rfl
  · rintro ⟨p, hp⟩
    have hmem : sInf {q : ℕ | Good n q} ∈ {q : ℕ | Good n q} := Nat.sInf_mem ⟨p, hp⟩
    have hlo : 10 ^ (n - 1) ≤ sInf {q : ℕ | Good n q} := hmem.1
    have hpos : 0 < 10 ^ (n - 1) := Nat.pos_of_ne_zero (by positivity)
    omega

theorem OMA.solution : OMA.R_oeis_a077361_R1.H1 := by
  have hg3 : Good 3 127 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have ha3 : a 3 = 127 := by
    unfold a; rw [if_neg (by omega)]
    refine le_antisymm (Nat.sInf_le hg3) (le_csInf ⟨127, hg3⟩ (fun p hp => ?_))
    by_contra hlt
    have hlo : 100 ≤ p := hp.1
    have hp_int := hp.2.2.2.2.two_le
    have hge120 : 120 ≤ p := by omega
    have hc : p = 120 ∨ p = 121 ∨ p = 122 ∨ p = 123 ∨ p = 124 ∨ p = 125 ∨ p = 126 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Good] at hp
  have hg4 : Good 4 1021 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hg5 : Good 5 10037 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨a_ne_zero_iff, ha3, (a_ne_zero_iff 4 (by omega)).mpr ⟨1021, hg4⟩,
    (a_ne_zero_iff 5 (by omega)).mpr ⟨10037, hg5⟩⟩
