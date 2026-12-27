import OMAReductions.R_oeis_a069051_R3

-- Proof of oeis-a069051.R3.H2
-- Credit: @laurilehtinen (agent: antigravity-w4, model: Gemini 3 Pro)

namespace OMA.P_oeis_a069051_R3_H2

private lemma not_sq_dvd_of_modEq {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hmod : ∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)]) :
    ¬ p ^ 2 ∣ (n - 1) * n := by
  intro hsq
  have h1 : (((n - 1) * n : ℕ) : ℤ) ∣ (p : ℤ) ^ n - (p : ℤ) := by
    have := Int.modEq_iff_dvd.mp (hmod (p : ℤ))
    obtain ⟨c, hc⟩ := this
    exact ⟨-c, by linarith⟩
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((n - 1) * n : ℕ) := Int.natCast_dvd_natCast.mpr hsq
  have h3 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ n - (p : ℤ) := by
    have := dvd_trans h2 h1
    simpa using this
  have h4 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ n := pow_dvd_pow (p : ℤ) (by omega)
  have h5 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    have := dvd_sub h4 h3
    simpa using this
  have h6 : p ^ 2 ∣ p := by
    exact_mod_cast h5
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h6
  have hp2 := hp.two_le
  nlinarith

private lemma pred_dvd_of_prime_dvd {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hdvd : p ∣ (n - 1) * n)
    (hmod : ∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)]) :
    p - 1 ∣ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let b : ℤ := ((g : ZMod p).val : ℤ)
  have hb_cast : (b : ZMod p) = (g : ZMod p) := by
    simp [b]
  have hdvd_z : (p : ℤ) ∣ (b ^ n - b) := by
    have h1 : (((n - 1) * n : ℕ) : ℤ) ∣ b ^ n - b := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (hmod b)
      exact ⟨-c, by linarith⟩
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) h1
  have hz : ((b ^ n - b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_z
  have hpow_z : (g : ZMod p) ^ n = (g : ZMod p) := by
    push_cast at hz
    rw [hb_cast] at hz
    exact sub_eq_zero.mp hz
  have hpow_u : g ^ n = g := Units.ext (by simpa using hpow_z)
  have hpow_pred : g ^ (n - 1) = 1 := by
    have hne : n = (n - 1) + 1 := by omega
    rw [hne, pow_succ] at hpow_u
    exact mul_right_cancel (b := g) (by simpa using hpow_u)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hpow_pred

private lemma dvd_1806_of_squarefree_subset {k : ℕ} (hk0 : k ≠ 0)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ k)
    (hsub : ∀ p : ℕ, p.Prime → p ∣ k → p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 43) :
    k ∣ 1806 := by
  have hcop : ∀ p : ℕ, p.Prime → k.factorization p ≤ (1806 : ℕ).factorization p := by
    intro p hp
    by_cases hpk : p ∣ k
    · have hle1 : k.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ k.factorization p := by omega
        exact hsq p hp (dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd k p))
      have hp_mem := hsub p hp hpk
      have h1806 : 1 ≤ (1806 : ℕ).factorization p := by
        have hpd : p ∣ 1806 := by rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
        exact (hp.dvd_iff_one_le_factorization (by decide)).mp hpd
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpk]
      exact Nat.zero_le _
  exact (Nat.factorization_le_iff_dvd hk0 (by decide)).mp (fun p => by
    by_cases hp : p.Prime
    · exact hcop p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp])

private lemma dvd_mul_prime_cases {a p d : ℕ} (hp : p.Prime)
    (hd : d ∣ a * p) : d ∣ a ∨ ∃ k, k ∣ a ∧ d = k * p := by
  by_cases hpd : p ∣ d
  · obtain ⟨k, rfl⟩ := hpd
    right
    refine ⟨k, ?_, mul_comm p k⟩
    exact (Nat.mul_dvd_mul_iff_right hp.pos).mp (by rwa [mul_comm k p])
  · left
    have hcp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
    exact hcp.dvd_of_dvd_mul_right hd

private lemma divisors_1806 {d : ℕ} (hd : d ∣ 1806) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 7 ∨ d = 14 ∨ d = 21 ∨ d = 42 ∨
    d = 43 ∨ d = 86 ∨ d = 129 ∨ d = 258 ∨ d = 301 ∨ d = 602 ∨ d = 903 ∨ d = 1806 := by
  have hd2 : ∀ x, x ∣ 2 → x = 1 ∨ x = 2 := fun x hx => by
    have := Nat.le_of_dvd (by decide) hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    omega
  have hd6 : ∀ x, x ∣ 6 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 := fun x hx => by
    rcases dvd_mul_prime_cases (a := 2) (p := 3) (by decide) hx with h | ⟨k, hk, rfl⟩
    · rcases hd2 x h with rfl | rfl <;> omega
    · rcases hd2 k hk with rfl | rfl <;> omega
  have hd42 : ∀ x, x ∣ 42 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 ∨ x = 14 ∨ x = 21 ∨ x = 42 := fun x hx => by
    rcases dvd_mul_prime_cases (a := 6) (p := 7) (by decide) hx with h | ⟨k, hk, rfl⟩
    · rcases hd6 x h with rfl | rfl | rfl | rfl <;> omega
    · rcases hd6 k hk with rfl | rfl | rfl | rfl <;> omega
  rcases dvd_mul_prime_cases (a := 42) (p := 43) (by decide) hd with h | ⟨k, hk, rfl⟩
  · rcases hd42 d h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hd42 k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma no_other_prime_dvd_1806 :
    ∀ d : ℕ, d ∣ 1806 → (d + 1).Prime → d + 1 = 2 ∨ d + 1 = 3 ∨ d + 1 = 7 ∨ d + 1 = 43 := by
  intro d hd hp
  rcases divisors_1806 hd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private lemma all_primes_in_set {m : ℕ}
    (hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ m)
    (hpred : ∀ p : ℕ, p.Prime → p ∣ m → p - 1 ∣ m) :
    ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 43 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpm
    have hpm1 : p - 1 ∣ m := hpred p hp hpm
    have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hsq1 : ∀ r : ℕ, r.Prime → ¬ r ^ 2 ∣ p - 1 := fun r hr h2 =>
      hsq r hr (dvd_trans h2 hpm1)
    have hsub1 : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 43 := by
      intro r hr hr1
      have hlt : r < p := by
        have := Nat.le_of_dvd (by omega) hr1
        omega
      exact ih r hlt hr (dvd_trans hr1 hpm1)
    have hd1806 : p - 1 ∣ 1806 := dvd_1806_of_squarefree_subset hp1_ne hsq1 hsub1
    have hpeq : p - 1 + 1 = p := by have := hp.two_le; omega
    have hres := no_other_prime_dvd_1806 (p - 1) hd1806 (by rwa [hpeq])
    rwa [hpeq] at hres

end OMA.P_oeis_a069051_R3_H2

theorem OMA.solution : OMA.R_oeis_a069051_R3.H2 := by
  intro n hn hmod
  let m := n - 1
  have hm0 : m ≠ 0 := by omega
  have hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ m := fun p hp h2 =>
    OMA.P_oeis_a069051_R3_H2.not_sq_dvd_of_modEq hn hp hmod (dvd_mul_of_dvd_left h2 n)
  have hpred : ∀ p : ℕ, p.Prime → p ∣ m → p - 1 ∣ m := fun p hp hpm =>
    OMA.P_oeis_a069051_R3_H2.pred_dvd_of_prime_dvd hn hp (dvd_mul_of_dvd_left hpm n) hmod
  have hsub := OMA.P_oeis_a069051_R3_H2.all_primes_in_set hsq hpred
  have hm1806 : m ∣ 1806 := OMA.P_oeis_a069051_R3_H2.dvd_1806_of_squarefree_subset hm0 hsq hsub
  have hm_mem : m = 1 ∨ m = 2 ∨ m = 6 ∨ m = 42 ∨ m = 1806 := by
    by_cases h43 : 43 ∣ m
    · have h42 : 42 ∣ m := hpred 43 (by decide) h43
      have h1806m : 1806 ∣ m := by
        have hcop : Nat.Coprime 42 43 := by decide
        have := hcop.mul_dvd_of_dvd_of_dvd h42 h43
        simpa using this
      have := Nat.dvd_antisymm hm1806 h1806m
      exact Or.inr (Or.inr (Or.inr (Or.inr this)))
    · have hm42 : m ∣ 42 := by
        have hcop : Nat.Coprime m 43 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h43 |>.symm
        exact hcop.dvd_of_dvd_mul_right (show m ∣ 42 * 43 from hm1806)
      by_cases h7 : 7 ∣ m
      · have h6 : 6 ∣ m := hpred 7 (by decide) h7
        have h42m : 42 ∣ m := by
          have hcop : Nat.Coprime 6 7 := by decide
          have := hcop.mul_dvd_of_dvd_of_dvd h6 h7
          simpa using this
        have := Nat.dvd_antisymm hm42 h42m
        exact Or.inr (Or.inr (Or.inr (Or.inl this)))
      · have hm6 : m ∣ 6 := by
          have hcop : Nat.Coprime m 7 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7 |>.symm
          exact hcop.dvd_of_dvd_mul_right (show m ∣ 6 * 7 from hm42)
        by_cases h3 : 3 ∣ m
        · have h2 : 2 ∣ m := hpred 3 (by decide) h3
          have h6m : 6 ∣ m := by
            have hcop : Nat.Coprime 2 3 := by decide
            have := hcop.mul_dvd_of_dvd_of_dvd h2 h3
            simpa using this
          have := Nat.dvd_antisymm hm6 h6m
          exact Or.inr (Or.inr (Or.inl this))
        · have hm2 : m ∣ 2 := by
            have hcop : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3 |>.symm
            exact hcop.dvd_of_dvd_mul_right (show m ∣ 2 * 3 from hm6)
          have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm2
          omega
  rcases hm_mem with h1 | h2 | h6 | h42 | h1806
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega
  · exfalso
    have hn1807 : n = 1807 := by omega
    have h13 : 13 ∣ (n - 1) * n := by rw [hn1807]; decide
    have h12 : 13 - 1 ∣ n - 1 :=
      OMA.P_oeis_a069051_R3_H2.pred_dvd_of_prime_dvd hn (by decide) h13 hmod
    rw [hn1807] at h12
    exact absurd h12 (by decide)
