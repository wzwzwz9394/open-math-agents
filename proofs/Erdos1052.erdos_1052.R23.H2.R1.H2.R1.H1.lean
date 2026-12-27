import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1

/-! Proof of Erdos1052.erdos_1052.R23.H2.R1.H2.R1.H1.

Take T = insert t (m.primeFactors.image (fun p => p ^ m.factorization p)).
Since 16 | t and m is odd, t is even while every prime power p ^ e_p
for p in m.primeFactors is odd, so t is not in the image. Distinct
primes have distinct positive prime powers, so the product over T equals
(1 + t^(-1)) * (u / m) = ((t + 1) * u) / (t * m) = 2 by u = t * (2 * m - u).
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1.H1 := by
  intro m t u ho hlt hdvd heq
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hlt
  have hu_pos : 0 < u :=
    Finset.prod_pos (fun _ _ => by omega)
  have ht_pos : 0 < t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, zero_mul] at heq
    omega
  have hpow_pos : ∀ p ∈ m.primeFactors, 0 < p ^ m.factorization p := fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hpow_odd : ∀ p ∈ m.primeFactors, Odd (p ^ m.factorization p) := by
    intro p hp
    have hpodd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact hpodd.pow
  let S : Finset ℕ := m.primeFactors.image (fun p => p ^ m.factorization p)
  have ht_not_mem : t ∉ S := by
    intro htmem
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp htmem
    have hteven : Even t := by
      have h2t : 2 ∣ t := (by norm_num : 2 ∣ 16).trans hdvd
      exact even_iff_two_dvd.mpr h2t
    have hpodd' : Odd t := hpeq ▸ hpow_odd p hp
    exact (Nat.not_even_iff_odd.mpr hpodd') hteven
  have hinj : Set.InjOn (fun p => p ^ m.factorization p) (m.primeFactors : Set ℕ) := by
    intro p hp q hq hpeq
    have hppr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hqpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hpe : 0 < m.factorization p :=
      hppr.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    have hp_dvd : p ∣ q ^ m.factorization q := by
      dsimp only at hpeq
      rw [← hpeq]
      exact dvd_pow_self p hpe.ne'
    exact (Nat.prime_dvd_prime_iff_eq hppr hqpr).mp (hppr.dvd_of_dvd_pow hp_dvd)
  refine ⟨insert t S, ?_, Finset.mem_insert_self t S, ?_, ?_⟩
  · calc (insert t S).card ≤ S.card + 1 := Finset.card_insert_le t S
      _ ≤ m.primeFactors.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ht_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqS
      exact hpow_pos p hp
  · rw [Finset.prod_insert ht_not_mem, Finset.prod_image hinj]
    have hprod_m : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      Nat.factorization_prod_pow_eq_self hm0
    have hprod_eq : ∏ p ∈ m.primeFactors, (1 + ((p ^ m.factorization p : ℕ) : ℝ)⁻¹) =
        (u : ℝ) / (m : ℝ) := by
      calc ∏ p ∈ m.primeFactors, (1 + ((p ^ m.factorization p : ℕ) : ℝ)⁻¹)
          = ∏ p ∈ m.primeFactors,
              (((1 + p ^ m.factorization p : ℕ) : ℝ) / ((p ^ m.factorization p : ℕ) : ℝ)) := by
            refine Finset.prod_congr rfl ?_
            intro p hp
            have hne : ((p ^ m.factorization p : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (hpow_pos p hp).ne'
            push_cast
            field_simp [hne]
            ring
        _ = ((∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) : ℕ) : ℝ) /
              ((∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) : ℝ) := by
            rw [Finset.prod_div_distrib]
            push_cast
            rfl
        _ = (u : ℝ) / (m : ℝ) := by
            rw [hprod_m]
    rw [hprod_eq]
    have hnat : (t + 1) * u = 2 * t * m := by
      zify [hlt.le] at heq ⊢
      linarith
    have hreal : ((t : ℝ) + 1) * (u : ℝ) = 2 * (t : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    have htne : (t : ℝ) ≠ 0 := by exact_mod_cast ht_pos.ne'
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    field_simp [htne, hmne]
    linarith
