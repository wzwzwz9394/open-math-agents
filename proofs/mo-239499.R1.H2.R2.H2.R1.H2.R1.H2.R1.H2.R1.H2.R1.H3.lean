import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-239499.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3: k = (d n - z) / 2 is an integer since d and n are odd.
-- Every listed identity is a linear combination of the two hypotheses, and each gcd is 1
-- because an explicit integer combination of the pair equals 1.

namespace OMA.MO239499H3Cert

theorem key (N d z e c : ℤ) (t : ℕ) (k : ℤ) (hk : d * N - 2 * k = z) (hz : z = -1 ∨ z = 1)
    (hN : 9 ≤ N) (hd : 0 < d) (hd2 : d % 2 = 1)
    (hq : (4 + N ^ 2) * d = 2 * (2 : ℤ) ^ t + z * N + 2 * e)
    (h8 : 8 * c = (4 + N ^ 2) * d ^ 2 - 2 * z * N * d + 1) :
    0 < k ∧ k % 2 = 1 ∧ d * N - 2 * k = z ∧ N * k = (2 : ℤ) ^ t - 2 * d + e ∧
      k ^ 2 + d ^ 2 = 2 * c ∧ Int.gcd N k = 1 ∧ Int.gcd d k = 1 ∧ Int.gcd d c = 1 := by
  have hz2 : z ^ 2 = 1 := by rcases hz with rfl | rfl <;> norm_num
  have hdn : 9 ≤ d * N := by nlinarith
  have hpos : 0 < k := by rcases hz with rfl | rfl <;> omega
  have h4 : 4 * (k ^ 2 + d ^ 2) = 4 * (2 * c) := by
    linear_combination (-(2 * k + d * N - z)) * hk + (-1 : ℤ) * h8 + hz2
  have hkc : k ^ 2 + d ^ 2 = 2 * c := by omega
  have hodd : k % 2 = 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a + 1 := ⟨d / 2, by omega⟩
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have e1 : (r + r) ^ 2 + (2 * a + 1) ^ 2 = 4 * (r ^ 2 + a ^ 2 + a) + 1 := by ring
      omega
    · omega
  have h2 : 2 * (N * k) = 2 * ((2 : ℤ) ^ t - 2 * d + e) := by
    linear_combination (-N) * hk + hq
  have hNk : N * k = (2 : ℤ) ^ t - 2 * d + e := by omega
  have g3 : Int.gcd d c = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-(4 + N ^ 2) * d + 2 * z * N, 8, by linear_combination h8⟩
  rcases hz with rfl | rfl
  · exact ⟨hpos, hodd, hk, hNk, hkc,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨-d, 2, by linear_combination (-1 : ℤ) * hk⟩,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨-N, 2, by linear_combination (-1 : ℤ) * hk⟩, g3⟩
  · exact ⟨hpos, hodd, hk, hNk, hkc,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨d, -2, by linear_combination hk⟩,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨N, -2, by linear_combination hk⟩, g3⟩

end OMA.MO239499H3Cert

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n c t d e z hn9 hn2 hd0 hd2 hz hq h8
  obtain ⟨a, ha⟩ : ∃ a, d = 2 * a + 1 := ⟨d / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (n : ℤ) = 2 * b + 1 := ⟨(n : ℤ) / 2, by omega⟩
  have hN : (9 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn9
  rcases hz with rfl | rfl
  · exact ⟨_, OMA.MO239499H3Cert.key (n : ℤ) d (-1) e (c : ℤ) t (2 * a * b + a + b + 1)
      (by rw [ha, hb]; ring) (Or.inl rfl) hN hd0 hd2 hq h8⟩
  · exact ⟨_, OMA.MO239499H3Cert.key (n : ℤ) d 1 e (c : ℤ) t (2 * a * b + a + b)
      (by rw [ha, hb]; ring) (Or.inr rfl) hN hd0 hd2 hq h8⟩
