import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

-- Step mo-239499.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H1: suppose c ≤ 45. Then c % 8 = 5 gives
-- c ∈ {5, 13, 21, 29, 37, 45}; 21 and 45 have the prime factor 3, and 37 needs 9 ∣ m (the order of
-- 2 mod 37 is 36). For c = 13 or 29 the order of 2 (12 or 28) gives 3 ∣ m or 7 ∣ m. Then
-- j k = 8 c - 1 and 4 m ∣ (j - k) ^ 2 + 12 with m > 367 odd leave only c = 13, m = 651 (a kernel
-- search). There B = 2 ^ 651 ∓ 2 ^ 326 + 1 is 5 mod 13 for the minus sign, and for the plus sign
-- (4 + n ^ 2) * 13 never matches B modulo 5.

namespace OMA.MO239499C45Cert

def X (c j : ℕ) : ℕ := (Int.natAbs ((j : ℤ) - (((8 * c - 1) / j : ℕ) : ℤ))) ^ 2 + 12

def Q (c j a b : ℕ) : Prop :=
  (367 < 100 * a + b ∧ (100 * a + b) % 2 = 1 ∧ (c = 13 → 3 ∣ 100 * a + b) ∧
    (c = 29 → 7 ∣ 100 * a + b) ∧ 4 * (100 * a + b) ∣ X c j) → c = 13 ∧ 100 * a + b = 651

instance (c j a b : ℕ) : Decidable (Q c j a b) := by unfold Q; infer_instance

theorem key : ∀ c ∈ ([5, 13, 29] : List ℕ), ∀ j < 8 * c, j ∣ 8 * c - 1 →
    ∀ a < X c j / 400 + 1, ∀ b < 100, Q c j a b := by
  decide +kernel

theorem mod5 : ∀ r < 5, (4 + r ^ 2) * 13 % 5 ≠ (2 ^ 651 + 2 ^ ((651 + 1) / 2) + 1) % 5 := by
  decide +kernel

theorem mod13 : (2 ^ 651 - 2 ^ ((651 + 1) / 2) + 1) % 13 = 5 := by
  decide +kernel

theorem ord13 : orderOf (2 : ZMod 13) = 12 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem ord29 : orderOf (2 : ZMod 29) = 28 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

theorem ord37 : orderOf (2 : ZMod 37) = 36 :=
  (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

end OMA.MO239499C45Cert

open OMA.MO239499C45Cert in
theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m n c j k B ε hm hm2 hm9 _ hc8 hr hB hcB hjk hdiv
  by_contra hc
  replace hc := not_lt.mp hc
  have hcases : c = 5 ∨ c = 13 ∨ c = 21 ∨ c = 29 ∨ c = 37 ∨ c = 45 := by omega
  have hcL : c ∈ ([5, 13, 29] : List ℕ) ∧ (c = 13 → 3 ∣ m) ∧ (c = 29 → 7 ∣ m) := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · have h := (hr 13 (by norm_num) dvd_rfl).2.2
      rw [ord13] at h
      exact ⟨by decide, fun _ => by simpa using h, fun h => absurd h (by decide)⟩
    · have h := (hr 3 Nat.prime_three (by norm_num)).1
      norm_num at h
    · have h := (hr 29 (by norm_num) dvd_rfl).2.2
      rw [ord29] at h
      exact ⟨by decide, fun h => absurd h (by decide), fun _ => by simpa using h⟩
    · have h := (hr 37 (by norm_num) dvd_rfl).2.2
      rw [ord37] at h
      exact absurd (by simpa using h) hm9
    · have h := (hr 3 Nat.prime_three (by norm_num)).1
      norm_num at h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      omega
    · exact h
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      omega
    · exact h
  have hjk' : 8 * c - 1 = j * k := by omega
  have hkd : (8 * c - 1) / j = k := by
    rw [hjk']
    exact Nat.mul_div_cancel_left k hj1
  have hjd : j ∣ 8 * c - 1 := ⟨k, hjk'⟩
  have hj8 : j < 8 * c := by
    have : j ≤ j * k := Nat.le_mul_of_pos_right j hk1
    omega
  have hdivN : 4 * m ∣ (Int.natAbs ((j : ℤ) - (k : ℤ))) ^ 2 + 12 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [sq_abs]
    exact_mod_cast hdiv
  have hpos : 0 < (Int.natAbs ((j : ℤ) - (k : ℤ))) ^ 2 + 12 := by positivity
  have hle := Nat.le_of_dvd hpos hdivN
  rw [← hkd] at hdivN hle
  change 4 * m ∣ X c j at hdivN
  change 4 * m ≤ X c j at hle
  have hm' : m = 100 * (m / 100) + m % 100 := by omega
  rw [hm'] at hdivN hm hm2 hcL
  obtain ⟨h13, h651⟩ := key c hcL.1 j hj8 hjd (m / 100) (by omega) (m % 100) (by omega)
    ⟨hm, hm2, hcL.2.1, hcL.2.2, hdivN⟩
  rw [← hm'] at h651
  subst h13 h651
  have h0 : B % 13 = 0 := by
    rw [← hcB]
    exact Nat.mul_mod_left _ _
  rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩
  · rw [hB, mod13] at h0
    exact absurd h0 (by decide)
  · have h1 : (4 + n ^ 2) * 13 % 5 = (4 + (n % 5) ^ 2) * 13 % 5 := by
      simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod]
    have h2 := mod5 (n % 5) (Nat.mod_lt _ (by norm_num))
    rw [← h1, hcB, hB] at h2
    exact h2 rfl
