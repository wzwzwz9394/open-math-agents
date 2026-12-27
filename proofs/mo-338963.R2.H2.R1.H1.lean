import OMAReductions.R_mo_338963_R2_H2_R1

namespace OMA.MO338963PowTwo

private theorem eight_dvd_choose_of_odd {n k : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k)
    (h₈ : 8 ∣ n) (hk₂ : ¬ 2 ∣ k) : 8 ∣ n.choose k := by
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hk₂).pow_left 3
  change Nat.Coprime 8 k at hcop
  have hchoose := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at hchoose
  have hprod := dvd_mul_of_dvd_left h₈ ((n-1).choose (k-1))
  rw [hchoose] at hprod
  exact hcop.dvd_of_dvd_mul_right hprod

private theorem right_divisible_by_eight {n k a : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k)
    (hkn : k ≤ n - 3) (ha : n = 2^a) (h₈ : 8 ∣ n) :
    8 ∣ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
  by_cases hk₂ : 2 ∣ k
  · have hn₂ : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 8) h₈)
    have hkmod : k % 2 = 0 := Nat.mod_eq_zero_of_dvd hk₂
    have hfirst : 2 ∣ n - 2 - k := by omega
    have hthird : 2 ∣ k - 2 := by omega
    have hkgrid : ¬ (2:ℕ)^a ∣ k := by
      rw [← ha]
      exact fun h => (by omega : ¬ n ≤ k) (Nat.le_of_dvd (by omega) h)
    have hb : 2 ∣ n.choose k := by
      simpa [← ha] using CharacterDegreeSieve.sparse_row Nat.prime_two a 1 k hkgrid
    have hfour : 4 ∣ (n-2-k)*(k-2) := Nat.mul_dvd_mul hfirst hthird
    have height : 8 ∣ ((n-2-k)*(k-2))*n.choose k := Nat.mul_dvd_mul hfour hb
    rw [show (n-2-k)*(k-1)*(k-2)*n.choose k =
      (((n-2-k)*(k-2))*n.choose k)*(k-1) by ac_rfl]
    exact dvd_mul_of_dvd_left height _
  · exact dvd_mul_of_dvd_right (eight_dvd_choose_of_odd hn hk h₈ hk₂) _

private theorem left_remainder_four {n j a : ℕ} (hn : 8 ≤ n) (hj : 2*j ≤ n - 1)
    (ha : n = 2^a) (h₈ : 8 ∣ n) :
    (2 * (n - 2) * (n - 1).choose j) % 8 = 4 := by
  have hunit : ¬ 2 ∣ (n-1).choose j := by
    have hj' : j < 1 * (2:ℕ)^a := by rw [one_mul, ← ha]; omega
    simpa [← ha] using CharacterDegreeSieve.hook_unit Nat.prime_two (m := 1)
      (by decide) (by decide) a j hj'
  have hodd : (n-1).choose j % 2 = 1 := by omega
  have hodd' : (((n-1).choose j) % 8) % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
  have hnmod : n % 8 = 0 := Nat.mod_eq_zero_of_dvd h₈
  have hfactor : (2 * (n - 2)) % 8 = 4 := by omega
  rw [Nat.mul_mod, hfactor]
  omega

end OMA.MO338963PowTwo

theorem OMA.solution : OMA.R_mo_338963_R2_H2_R1.H1 := by
  intro n k j hn ⟨a, ha⟩ hk hkn _ hj
  have ha₃ : 3 ≤ a := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a ≤ 2 by omega)
    rw [← ha] at hle
    omega
  have hn₈ : 8 ∣ n := by
    rw [ha, show 8 = (2:ℕ)^3 by decide]
    exact pow_dvd_pow 2 ha₃
  have hleft := OMA.MO338963PowTwo.left_remainder_four hn hj ha hn₈
  have hright := Nat.mod_eq_zero_of_dvd
    (OMA.MO338963PowTwo.right_divisible_by_eight hn hk hkn ha hn₈)
  exact fun h => by rw [h, hright] at hleft; omega
