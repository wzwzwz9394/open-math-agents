import OMAReductions.R_mo_222646_R1_H1_R1


private lemma odd_sq_mod_eight {u : ℕ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  have h8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hmul : u ^ 2 % 8 = ((u % 8) ^ 2) % 8 := by
    rw [sq, Nat.mul_mod, ← sq]
  rcases h8 with h | h | h | h <;> rw [hmul, h] <;> decide

theorem OMA.solution : OMA.R_mo_222646_R1_H1_R1.H1 := by
  intro y₁ y₂ y₃ hy₁ hy₂ hy₃ hpyth hv
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValNat 2 y₁
  have hk_dvd1 : 2 ^ k ∣ y₁ := pow_padicValNat_dvd
  have hk1_not_dvd1 : ¬ (2 ^ (k + 1) ∣ y₁) :=
    (padicValNat_dvd_iff_le (by omega)).not.mpr (by omega)
  have hk1_dvd2 : 2 ^ (k + 1) ∣ y₂ :=
    (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
  obtain ⟨u₁, hu₁⟩ := hk_dvd1
  obtain ⟨w₂, hw₂⟩ := hk1_dvd2
  have hu₁_odd : u₁ % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ u₁ := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, rfl⟩ := h2
    apply hk1_not_dvd1
    refine ⟨t, ?_⟩
    rw [hu₁, pow_succ]
    ring
  have hy2_eq : y₂ = 2 ^ k * (2 * w₂) := by
    rw [hw₂, pow_succ]
    ring
  have h2k_dvd_y3sq : (2 ^ k) ^ 2 ∣ y₃ ^ 2 := by
    rw [← hpyth, hu₁, hy2_eq]
    refine ⟨u₁ ^ 2 + (2 * w₂) ^ 2, by ring⟩
  have hk_dvd3 : 2 ^ k ∣ y₃ := (Nat.pow_dvd_pow_iff (by norm_num)).mp h2k_dvd_y3sq
  obtain ⟨u₃, hu₃⟩ := hk_dvd3
  have hpow_pos : 0 < (2 ^ k) ^ 2 := Nat.pow_pos (Nat.pow_pos (by norm_num))
  have hu_pyth : u₁ ^ 2 + (2 * w₂) ^ 2 = u₃ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hpow_pos
    calc (2 ^ k) ^ 2 * (u₁ ^ 2 + (2 * w₂) ^ 2)
        = (2 ^ k * u₁) ^ 2 + (2 ^ k * (2 * w₂)) ^ 2 := by ring
      _ = y₁ ^ 2 + y₂ ^ 2 := by rw [← hu₁, ← hy2_eq]
      _ = y₃ ^ 2 := hpyth
      _ = (2 ^ k) ^ 2 * u₃ ^ 2 := by rw [hu₃]; ring
  have hu₃_odd : u₃ % 2 = 1 := by
    have hmod2 : (u₁ ^ 2 + (2 * w₂) ^ 2) % 2 = u₃ ^ 2 % 2 := congrArg (· % 2) hu_pyth
    have hu1_sq_mod2 : u₁ ^ 2 % 2 = 1 := by
      have h8 := odd_sq_mod_eight hu₁_odd
      omega
    have hw_mod2 : (2 * w₂) ^ 2 % 2 = 0 := by
      have : (2 * w₂) ^ 2 = 2 * (2 * w₂ ^ 2) := by ring
      omega
    have hu3_sq_mod2 : u₃ ^ 2 % 2 = 1 := by omega
    by_contra hev3
    have h0 : u₃ % 2 = 0 := by omega
    have : u₃ ^ 2 % 2 = 0 := by
      rw [sq, Nat.mul_mod, h0]
    omega
  have hk1_not_dvd3 : ¬ (2 ^ (k + 1) ∣ y₃) := by
    rintro ⟨t, ht⟩
    have : 2 ^ k * u₃ = 2 ^ k * (2 * t) := by
      rw [← hu₃, ht, pow_succ]; ring
    have hu3_eq : u₃ = 2 * t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num)) this
    omega
  have hv3_ge : k ≤ padicValNat 2 y₃ :=
    (padicValNat_dvd_iff_le (by omega)).mp ⟨u₃, hu₃⟩
  have hv3_not_ge : ¬ (k + 1 ≤ padicValNat 2 y₃) :=
    fun hle => hk1_not_dvd3 ((padicValNat_dvd_iff_le (by omega)).mpr hle)
  have hv3_eq : padicValNat 2 y₃ = k := by omega
  have hw₂_even : 2 ∣ w₂ := by
    have h1_8 := odd_sq_mod_eight hu₁_odd
    have h3_8 := odd_sq_mod_eight hu₃_odd
    have hmod8 := congrArg (· % 8) hu_pyth
    have hw_sq_mod8 : (4 * w₂ ^ 2) % 8 = 0 := by
      have : (2 * w₂) ^ 2 = 4 * w₂ ^ 2 := by ring
      omega
    by_contra hw_odd
    have hw1 : w₂ % 2 = 1 := by omega
    have hw8 := odd_sq_mod_eight hw1
    have : (4 * w₂ ^ 2) % 8 = 4 := by omega
    omega
  obtain ⟨z₂, rfl⟩ := hw₂_even
  have hk2_dvd2 : 2 ^ (k + 2) ∣ y₂ := by
    refine ⟨z₂, ?_⟩
    rw [hy2_eq, pow_add]
    ring
  have hv2_ge : k + 2 ≤ padicValNat 2 y₂ :=
    (padicValNat_dvd_iff_le (by omega)).mp hk2_dvd2
  exact ⟨hv3_eq, hv2_ge⟩
