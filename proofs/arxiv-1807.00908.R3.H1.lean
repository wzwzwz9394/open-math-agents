import OMAReductions.R_arxiv_1807_00908_R3

-- Proof of arxiv-1807.00908.R3.H1: two distinct odd predecessors prime to 7 at cost <= 147m.

private lemma mk_pos (m j : ℕ) (hj2 : 2 ≤ j) (hj10 : j ≤ 10)
    (h7 : (2 ^ j * m) % 7 = 1) (h49 : (2 ^ j * m) % 49 ≠ 1) :
    let x := (2 ^ j * m - 1) / 7
    x ≤ 147 * m ∧ x % 2 = 1 ∧ x % 7 ≠ 0 ∧ OMA.S_arxiv_1807_00908.f x = 2 ^ j * m := by
  have hpow_ge : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
  have hpow_le : 2 ^ j ≤ 1024 := by
    calc 2 ^ j ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hj10
      _ = 1024 := by norm_num
  have h4dvd : 4 ∣ 2 ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    exact ⟨2 ^ d, by rw [pow_add]; ring⟩
  dsimp only
  have hle : 2 ^ j * m ≤ 1024 * m := Nat.mul_le_mul_right m hpow_le
  have hmod4 : (2 ^ j * m) % 4 = 0 := by
    obtain ⟨t, ht⟩ := h4dvd
    rw [ht, mul_assoc]; omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold OMA.S_arxiv_1807_00908.f
  have hx4 : (2 ^ j * m - 1) / 7 % 4 = 1 := by omega
  rw [if_pos hx4]
  omega

private lemma mk_neg (m j : ℕ) (hm : 0 < m) (hj2 : 2 ≤ j) (hj10 : j ≤ 10)
    (h7 : (2 ^ j * m) % 7 = 6) (h49 : (2 ^ j * m) % 49 ≠ 48) :
    let x := (2 ^ j * m + 1) / 7
    x ≤ 147 * m ∧ x % 2 = 1 ∧ x % 7 ≠ 0 ∧ OMA.S_arxiv_1807_00908.f x = 2 ^ j * m := by
  have hpow_ge : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
  have hpow_le : 2 ^ j ≤ 1024 := by
    calc 2 ^ j ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hj10
      _ = 1024 := by norm_num
  have h4dvd : 4 ∣ 2 ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    exact ⟨2 ^ d, by rw [pow_add]; ring⟩
  dsimp only
  have hle : 2 ^ j * m ≤ 1024 * m := Nat.mul_le_mul_right m hpow_le
  have hmod4 : (2 ^ j * m) % 4 = 0 := by
    obtain ⟨t, ht⟩ := h4dvd
    rw [ht, mul_assoc]; omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold OMA.S_arxiv_1807_00908.f
  have hx4_1 : (2 ^ j * m + 1) / 7 % 4 ≠ 1 := by omega
  have hx4_3 : (2 ^ j * m + 1) / 7 % 4 = 3 := by omega
  rw [if_neg hx4_1, if_pos hx4_3]
  omega

private lemma two_of_three (m j0 : ℕ) (hj2 : 2 ≤ j0) (hj4 : j0 ≤ 4)
    (hm7 : m % 7 ≠ 0) (target : ℕ) :
    ∃ j1 j2 : ℕ, 2 ≤ j1 ∧ j1 < j2 ∧ j2 ≤ 10 ∧
      (j1 = j0 ∨ j1 = j0 + 3 ∨ j1 = j0 + 6) ∧
      (j2 = j0 ∨ j2 = j0 + 3 ∨ j2 = j0 + 6) ∧
      (2 ^ j1 * m) % 49 ≠ target ∧ (2 ^ j2 * m) % 49 ≠ target := by
  have hne1 : (2 ^ j0 * m) % 49 ≠ (2 ^ (j0 + 3) * m) % 49 := by
    have : 2 ^ (j0 + 3) * m = 8 * (2 ^ j0 * m) := by rw [pow_add]; ring
    rw [this]; interval_cases j0 <;> omega
  have hne2 : (2 ^ j0 * m) % 49 ≠ (2 ^ (j0 + 6) * m) % 49 := by
    have : 2 ^ (j0 + 6) * m = 64 * (2 ^ j0 * m) := by rw [pow_add]; ring
    rw [this]; interval_cases j0 <;> omega
  have hne3 : (2 ^ (j0 + 3) * m) % 49 ≠ (2 ^ (j0 + 6) * m) % 49 := by
    have h1 : 2 ^ (j0 + 3) * m = 8 * (2 ^ j0 * m) := by rw [pow_add]; ring
    have h2 : 2 ^ (j0 + 6) * m = 64 * (2 ^ j0 * m) := by rw [pow_add]; ring
    rw [h1, h2]; interval_cases j0 <;> omega
  by_cases c0 : (2 ^ j0 * m) % 49 = target
  · exact ⟨j0 + 3, j0 + 6, by omega, by omega, by omega,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega, by omega⟩
  · by_cases c1 : (2 ^ (j0 + 3) * m) % 49 = target
    · exact ⟨j0, j0 + 6, by omega, by omega, by omega,
        Or.inl rfl, Or.inr (Or.inr rfl), c0, by omega⟩
    · exact ⟨j0, j0 + 3, by omega, by omega, by omega,
        Or.inl rfl, Or.inr (Or.inl rfl), c0, c1⟩

theorem OMA.solution : OMA.R_arxiv_1807_00908_R3.H1 := by
  intro m hm2 hm7
  have hm_pos : 0 < m := by omega
  have hpos_pair : ∀ j0 : ℕ, 2 ≤ j0 → j0 ≤ 4 → (2 ^ j0 * m) % 7 = 1 →
      ∃ x y, (x ≤ 147 * m ∧ x % 2 = 1 ∧ x % 7 ≠ 0 ∧ ∃ j, OMA.S_arxiv_1807_00908.f x = 2 ^ j * m) ∧
             (y ≤ 147 * m ∧ y % 2 = 1 ∧ y % 7 ≠ 0 ∧ ∃ j, OMA.S_arxiv_1807_00908.f y = 2 ^ j * m) ∧
             x ≠ y := by
    intro j0 hj2 hj4 hbase
    obtain ⟨j1, j2, h1l, h12, h2u, h1c, h2c, h1n, h2n⟩ := two_of_three m j0 hj2 hj4 hm7 1
    have hmod7 : ∀ j, (j = j0 ∨ j = j0 + 3 ∨ j = j0 + 6) → (2 ^ j * m) % 7 = 1 := by
      rintro j (rfl | rfl | rfl)
      · exact hbase
      · have : 2 ^ (j0 + 3) * m = 8 * (2 ^ j0 * m) := by rw [pow_add]; ring
        rw [this]; omega
      · have : 2 ^ (j0 + 6) * m = 64 * (2 ^ j0 * m) := by rw [pow_add]; ring
        rw [this]; omega
    have p1 := mk_pos m j1 h1l (by omega) (hmod7 j1 h1c) h1n
    have p2 := mk_pos m j2 (by omega) (by omega) (hmod7 j2 h2c) h2n
    have hne : (2 ^ j1 * m - 1) / 7 ≠ (2 ^ j2 * m - 1) / 7 := by
      intro heq
      have hlt : 2 ^ j1 * m < 2 ^ j2 * m :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) h12) hm_pos
      have r1 := hmod7 j1 h1c
      have r2 := hmod7 j2 h2c
      omega
    exact ⟨_, _, ⟨p1.1, p1.2.1, p1.2.2.1, j1, p1.2.2.2⟩,
      ⟨p2.1, p2.2.1, p2.2.2.1, j2, p2.2.2.2⟩, hne⟩
  have hneg_pair : ∀ j0 : ℕ, 2 ≤ j0 → j0 ≤ 4 → (2 ^ j0 * m) % 7 = 6 →
      ∃ x y, (x ≤ 147 * m ∧ x % 2 = 1 ∧ x % 7 ≠ 0 ∧ ∃ j, OMA.S_arxiv_1807_00908.f x = 2 ^ j * m) ∧
             (y ≤ 147 * m ∧ y % 2 = 1 ∧ y % 7 ≠ 0 ∧ ∃ j, OMA.S_arxiv_1807_00908.f y = 2 ^ j * m) ∧
             x ≠ y := by
    intro j0 hj2 hj4 hbase
    obtain ⟨j1, j2, h1l, h12, h2u, h1c, h2c, h1n, h2n⟩ := two_of_three m j0 hj2 hj4 hm7 48
    have hmod7 : ∀ j, (j = j0 ∨ j = j0 + 3 ∨ j = j0 + 6) → (2 ^ j * m) % 7 = 6 := by
      rintro j (rfl | rfl | rfl)
      · exact hbase
      · have : 2 ^ (j0 + 3) * m = 8 * (2 ^ j0 * m) := by rw [pow_add]; ring
        rw [this]; omega
      · have : 2 ^ (j0 + 6) * m = 64 * (2 ^ j0 * m) := by rw [pow_add]; ring
        rw [this]; omega
    have p1 := mk_neg m j1 hm_pos h1l (by omega) (hmod7 j1 h1c) h1n
    have p2 := mk_neg m j2 hm_pos (by omega) h2u (hmod7 j2 h2c) h2n
    have hne : (2 ^ j1 * m + 1) / 7 ≠ (2 ^ j2 * m + 1) / 7 := by
      intro heq
      have hlt : 2 ^ j1 * m < 2 ^ j2 * m :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) h12) hm_pos
      have r1 := hmod7 j1 h1c
      have r2 := hmod7 j2 h2c
      omega
    exact ⟨_, _, ⟨p1.1, p1.2.1, p1.2.2.1, j1, p1.2.2.2⟩,
      ⟨p2.1, p2.2.1, p2.2.2.1, j2, p2.2.2.2⟩, hne⟩
  have hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h
  · exact hpos_pair 3 (by norm_num) (by norm_num) (by omega)
  · exact hpos_pair 2 (by norm_num) (by norm_num) (by omega)
  · exact hneg_pair 4 (by norm_num) (by norm_num) (by omega)
  · exact hpos_pair 4 (by norm_num) (by norm_num) (by omega)
  · exact hneg_pair 2 (by norm_num) (by norm_num) (by omega)
  · exact hneg_pair 3 (by norm_num) (by norm_num) (by omega)
