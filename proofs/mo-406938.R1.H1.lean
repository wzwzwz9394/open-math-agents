import OMAReductions.R_mo_406938_R1


private lemma pow_mod_two : ∀ (k m : ℕ), 1 ≤ m → (k ^ m) % 2 = k % 2
  | _, 0, h => by omega
  | k, 1, _ => by simp
  | k, m + 2, _ => by
    have ih := pow_mod_two k (m + 1) (by omega)
    rw [pow_succ, Nat.mul_mod, ih]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma four_le_pow {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 4 ≤ x ^ y := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
    _ ≤ x ^ y := Nat.pow_le_pow_right (by omega) hy

theorem OMA.solution : OMA.R_mo_406938_R1.H1 := by
  intro a b c d e ha hb hc hd he heq
  have hab : (a ^ b) % 2 = a % 2 := pow_mod_two a b (by omega)
  have hbc : (b ^ c) % 2 = b % 2 := pow_mod_two b c (by omega)
  have hca : (c ^ a) % 2 = c % 2 := pow_mod_two c a (by omega)
  have hde : (d ^ e) % 2 = d % 2 := pow_mod_two d e (by omega)
  have hpar : (a + b + c) % 2 = d % 2 := by
    have hm := congrArg (· % 2) heq
    omega
  have h12 : 12 ≤ d ^ e := by
    have h1 : 4 ≤ a ^ b := four_le_pow ha hb
    have h2 : 4 ≤ b ^ c := four_le_pow hb hc
    have h3 : 4 ≤ c ^ a := four_le_pow hc ha
    omega
  exact ⟨hpar, h12⟩
