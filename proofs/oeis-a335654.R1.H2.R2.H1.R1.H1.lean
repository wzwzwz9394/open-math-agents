import OMAReductions.R_oeis_a335654_R1_H2_R2_H1_R1

/-!
# Proof of oeis-a335654.R1.H2.R2.H1.R1.H1

The divisibilities `2 ∣ m`, `3 ∣ m`, `p ∣ m`, and `q ∣ m` by four distinct primes with `p, q > 3`
force `6 * p * q ∣ m ≤ 300`, hence `{p, q} = {5, 7}` and `m = 210`. The condition on `w` leaves
only `w = 7`, forcing `p = 7` and `q = 5`. Then `z ∈ {5, 15, 35, 105}`; `z = 5` violates the
prime-power residue hypothesis, while none of `15, 35, 105` satisfies `z ^ 2 = 1 + x ^ 2 + y ^ 2`
for even divisors `x < y` of `210`.
-/

namespace OMA.P_oeis_a335654_R1_H2_R2_H1_R1_H1

private def evenDivs210 : List ℕ := [2, 6, 10, 14, 30, 42, 70, 210]

private lemma mem_evenDivs210_aux :
    (List.range 211).all (fun d =>
      !(Nat.blt 0 d && (d % 2 == 0) && (210 % d == 0)) || evenDivs210.contains d) = true := by
  decide

private lemma mem_evenDivs210 {d : ℕ} (hd0 : 0 < d) (hd2 : 2 ∣ d) (hd210 : d ∣ 210) :
    d ∈ evenDivs210 := by
  have hd_le : d ≤ 210 := Nat.le_of_dvd (by decide) hd210
  have hmem : d ∈ List.range 211 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp mem_evenDivs210_aux d hmem
  have hcond : (Nat.blt 0 d && (d % 2 == 0) && (210 % d == 0)) = true := by
    simp [Nat.blt_eq, hd0, Nat.mod_eq_zero_of_dvd hd2, Nat.mod_eq_zero_of_dvd hd210]
  rw [hcond] at h
  simpa [List.contains_eq_mem] using h

private lemma odd_div_210_cases_aux :
    (List.range 211).all (fun z =>
      !((210 % z == 0) && (z % 2 == 1) && (z % 5 == 0)) ||
        ([5, 15, 35, 105] : List ℕ).contains z) = true := by
  decide

private lemma w_div_210_cases_aux :
    (List.range 211).all (fun w =>
      !((210 % w == 0) && (w % 3 != 0) && ((w % 8 == 5) || (w % 8 == 7))) ||
        ([5, 7] : List ℕ).contains w) = true := by
  decide

private lemma no_z_eq_aux :
    ([15, 35, 105] : List ℕ).all (fun z =>
      evenDivs210.all (fun x =>
        evenDivs210.all (fun y =>
          !(Nat.blt x y) || (z * z != 1 + x * x + y * y)))) = true := by
  decide

private lemma prime_gt3_le10 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h10 : p ≤ 10) :
    p = 5 ∨ p = 7 := by
  have : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · left; rfl
  · exact absurd hp (by decide)
  · right; rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private theorem main_proof : OMA.R_oeis_a335654_R1_H2_R2_H1_R1.H1 := by
  intro m w z p q hm300 hm0 h3m _h9m hwm h3w hw8 hp hp3 hpw _hp8 hu hzm hzpow hq hq3 hqz hqp hx
  exfalso
  obtain ⟨u, v, hu0, huv, hu2, hv2, hum, hvm, hw_eq⟩ := hu
  obtain ⟨x, y, hx0, hxy, hx2, hy2, hxm, hym, hz_eq⟩ := hx
  have h2m : 2 ∣ m := dvd_trans hu2 hum
  have hpm : p ∣ m := dvd_trans hpw hwm
  have hqm : q ∣ m := dvd_trans hqz hzm
  have hcop23 : Nat.Coprime 2 3 := by decide
  have h6m : 6 ∣ m := hcop23.mul_dvd_of_dvd_of_dvd h2m h3m
  have hcop6p : Nat.Coprime 6 p := by
    change Nat.Coprime (2 * 3) p
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    · exact (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have h6pm : 6 * p ∣ m := hcop6p.mul_dvd_of_dvd_of_dvd h6m hpm
  have hcop6pq : Nat.Coprime (6 * p) q := by
    refine Nat.Coprime.mul_left ?_ ?_
    · change Nat.Coprime (2 * 3) q
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
      · exact (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
    · exact (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
  have h6pqm : 6 * p * q ∣ m := hcop6pq.mul_dvd_of_dvd_of_dvd h6pm hqm
  have h6pq_le : 6 * p * q ≤ 300 := le_trans (Nat.le_of_dvd hm0 h6pqm) hm300
  have hp5 : 5 ≤ p := by
    have : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
    omega
  have hq5 : 5 ≤ q := by
    have : q ≠ 4 := by intro h; subst h; exact absurd hq (by decide)
    omega
  have hp10 : p ≤ 10 := by nlinarith
  have hq10 : q ≤ 10 := by nlinarith
  have hp_cases : p = 5 ∨ p = 7 := prime_gt3_le10 hp hp3 hp10
  have hq_cases : q = 5 ∨ q = 7 := prime_gt3_le10 hq hq3 hq10
  have hpq35 : p * q = 35 := by
    rcases hp_cases with rfl | rfl <;> rcases hq_cases with rfl | rfl <;> omega
  have h210m : 210 ∣ m := by
    have : 6 * p * q = 210 := by rw [mul_assoc, hpq35]; norm_num
    rwa [this] at h6pqm
  have hm210 : m = 210 := by
    obtain ⟨k, hk⟩ := h210m
    have hk1 : k = 1 := by omega
    omega
  subst hm210
  have hw_le : w ≤ 210 := Nat.le_of_dvd (by decide) hwm
  have hw_mem : w ∈ ([5, 7] : List ℕ) := by
    have h := List.all_eq_true.mp w_div_210_cases_aux w (List.mem_range.mpr (by omega))
    have h1 : 210 % w = 0 := Nat.mod_eq_zero_of_dvd hwm
    have h2 : w % 3 ≠ 0 := fun h0 => h3w (Nat.dvd_of_mod_eq_zero h0)
    have hcond : ((210 % w == 0) && (w % 3 != 0) && ((w % 8 == 5) || (w % 8 == 7))) = true := by
      rcases hw8 with hw5 | hw7
      · simp [h1, h2, hw5]
      · simp [h1, h2, hw7]
    rw [hcond] at h
    simpa [List.contains_eq_mem] using h
  have hw7 : w = 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
    rcases hw_mem with rfl | rfl
    · have hu_ge2 : 2 ≤ u := Nat.le_of_dvd hu0 hu2
      have hv_ge4 : 4 ≤ v := by
        obtain ⟨k, rfl⟩ := hv2
        omega
      nlinarith
    · rfl
  subst hw7
  have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpw
  have hq5_eq : q = 5 := by omega
  subst hp7; subst hq5_eq
  have hz_odd : z % 2 = 1 := by
    obtain ⟨a, rfl⟩ := hx2
    obtain ⟨b, rfl⟩ := hy2
    have hsq : (z * z) % 2 = 1 := by
      have : z * z = 1 + 2 * (2 * a * a + 2 * b * b) := by nlinarith
      omega
    have hm := Nat.mul_mod z z 2
    rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · rw [h0] at hm; omega
    · exact h1
  have hz_le : z ≤ 210 := Nat.le_of_dvd (by decide) hzm
  have hz_mem : z ∈ ([5, 15, 35, 105] : List ℕ) := by
    have h := List.all_eq_true.mp odd_div_210_cases_aux z (List.mem_range.mpr (by omega))
    have hcond : ((210 % z == 0) && (z % 2 == 1) && (z % 5 == 0)) = true := by
      simp [Nat.mod_eq_zero_of_dvd hzm, hz_odd, Nat.mod_eq_zero_of_dvd hqz]
    rw [hcond] at h
    simpa [List.contains_eq_mem] using h
  have hz_ne5 : z ≠ 5 := by
    intro h5; subst h5
    have := hzpow 5 1 (by omega) (by norm_num)
    omega
  have hz_mem3 : z ∈ ([15, 35, 105] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_mem ⊢
    rcases hz_mem with rfl | h
    · exact absurd rfl hz_ne5
    · exact h
  have hx_mem : x ∈ evenDivs210 := mem_evenDivs210 hx0 hx2 hxm
  have hy_mem : y ∈ evenDivs210 := mem_evenDivs210 (by omega) hy2 hym
  have h1 := List.all_eq_true.mp no_z_eq_aux z hz_mem3
  have h2 := List.all_eq_true.mp h1 x hx_mem
  have h3 := List.all_eq_true.mp h2 y hy_mem
  have hlt : Nat.blt x y = true := by simp [Nat.blt_eq, hxy]
  rw [hlt] at h3
  simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h3
  apply h3
  have : z ^ 2 = z * z := sq z
  have : x ^ 2 = x * x := sq x
  have : y ^ 2 = y * y := sq y
  linarith

end OMA.P_oeis_a335654_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a335654_R1_H2_R2_H1_R1.H1 :=
  OMA.P_oeis_a335654_R1_H2_R2_H1_R1_H1.main_proof
