import OMAReductions.R_oeis_a068869_R1_H1_R2

namespace FactorialABC

private theorem four_mul_sq_dvd_factorial {n : ℕ} (hn : 10 ≤ n) (he : Even n) :
    4 * n ^ 2 ∣ n.factorial := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
  have hm : m - 1 + 1 = m := by omega
  have hnm : 2 * m - 1 + 1 = 2 * m := by omega
  have hm_factorial : m.factorial = m * (m - 1).factorial := by
    simpa only [hm] using Nat.factorial_succ (m - 1)
  have hn_factorial : (2 * m).factorial = (2 * m) * (2 * m - 1).factorial := by
    simpa only [hnm] using Nat.factorial_succ (2 * m - 1)
  have h₈ : 8 ∣ (m - 1).factorial :=
    (show 8 ∣ (4 : ℕ).factorial by decide).trans (Nat.factorial_dvd_factorial (by omega))
  have hm_dvd : m * 8 ∣ (2 * m - 1).factorial := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (show m ≤ 2 * m - 1 by omega))
    rw [hm_factorial]
    exact Nat.mul_dvd_mul_left m h₈
  calc
    4 * (2 * m) ^ 2 = (2 * m) * (m * 8) := by ring
    _ ∣ (2 * m).factorial := by
      rw [hn_factorial]
      exact Nat.mul_dvd_mul_left (2 * m) hm_dvd

private theorem normalize_root {n r : ℕ} (hn : 10 ≤ n) (he : Even n)
    (hr : n.factorial + n ^ 2 = r ^ 2) : ∃ b : ℕ, r = n * b ∧ Odd b := by
  have hdiv := four_mul_sq_dvd_factorial hn he
  have hfact : n ^ 2 ∣ n.factorial :=
    (show n ^ 2 ∣ 4 * n ^ 2 from ⟨4, by ring⟩).trans hdiv
  have hroot : n ^ 2 ∣ r ^ 2 := hr ▸ dvd_add hfact dvd_rfl
  obtain ⟨b, hb⟩ := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hroot
  obtain ⟨c, hc⟩ := hdiv
  have hsq : n ^ 2 * (4 * c + 1) = n ^ 2 * b ^ 2 := calc
    _ = n.factorial + n ^ 2 := by rw [hc]; ring
    _ = r ^ 2 := hr
    _ = _ := by rw [hb]; ring
  have hb_sq := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < n) 2) hsq
  have hb_odd : Odd b := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (odd_iff_exists_bit1.mpr ⟨2 * c, by omega⟩)
  exact ⟨b, hb, hb_odd⟩

theorem normalize {n : ℕ} (hn : 10 ≤ n) (he : Even n) :
    IsSquare (n.factorial + n ^ 2) ↔ ∃ a : ℕ, 0 < a ∧ n.factorial = 4 * n ^ 2 * a * (a + 1) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨b, hb, hb_odd⟩ := normalize_root hn he hr
    obtain ⟨a, ha⟩ := odd_iff_exists_bit1.mp hb_odd
    have hfact : n.factorial = 4 * n ^ 2 * a * (a + 1) := Nat.add_right_cancel (calc
      n.factorial + n ^ 2 = r ^ 2 := hr
      _ = 4 * n ^ 2 * a * (a + 1) + n ^ 2 := by rw [hb, ha]; ring)
    have ha_pos : 0 < a := by
      by_contra! h
      have ha_zero : a = 0 := by omega
      exact n.factorial_ne_zero (by simpa [ha_zero] using hfact)
    exact ⟨a, ha_pos, hfact⟩
  · rintro ⟨a, _, hfact⟩
    refine ⟨n * (2 * a + 1), ?_⟩
    rw [hfact]
    ring

end FactorialABC

namespace FactorialABC
open UniqueFactorizationMonoid

theorem radical_dvd_primorial {n a : ℕ} (he : n.factorial = 4*n^2*a*(a+1)) :
    radical (a*(a+1)) ∣ primorial n := by
  apply (Nat.radical_dvd_iff (primorial_pos n).ne').mpr
  rw [primeFactors_primorial]
  intro p hp
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primesLE.mpr
  have hdiv : a*(a+1) ∣ n.factorial := by
    rw [he, Nat.mul_assoc (4*n^2)]
    exact dvd_mul_left _ _
  exact ⟨hprime.dvd_factorial.mp (hd.trans hdiv),hprime⟩

theorem radical_bound {n a : ℕ} (he : n.factorial = 4*n^2*a*(a+1)) :
    radical (a*(a+1)) ≤ 4^n :=
  (Nat.le_of_dvd (primorial_pos n) (radical_dvd_primorial he)).trans (primorial_le_four_pow n)
end FactorialABC

namespace FactorialABC

/-- A threshold above which the factorial equation forces `a + 1` past `C * (4 ^ n) ^ K`. -/
def growthThreshold (C K : ℕ) : ℕ :=
  2 * max C (4 ^ (4 * K + 4))

theorem lt_succ_of_factorial_eq (C K : ℕ) {n a : ℕ}
    (heven : Even n) (hthreshold : growthThreshold C K ≤ n)
    (heq : n.factorial = 4 * n ^ 2 * a * (a + 1)) :
    C * (4 ^ n) ^ K < a + 1 := by
  obtain ⟨m, hn⟩ := heven
  have hm : max C (4 ^ (4 * K + 4)) ≤ m := by
    rw [growthThreshold, hn] at hthreshold
    omega
  have hmC : C ≤ m := (le_max_left _ _).trans hm
  have hm4 : 4 ^ (4 * K + 4) ≤ m := (le_max_right _ _).trans hm
  have hmpos : 0 < m := (pow_pos (by decide : 0 < (4 : ℕ)) _).trans_le hm4
  have hnpos : 0 < n := by omega
  have hlower : (4 ^ (4 * K + 4)) ^ m < n.factorial := by
    calc
      (4 ^ (4 * K + 4)) ^ m < (m + 1) ^ m :=
        Nat.pow_lt_pow_left (Nat.lt_succ_of_le hm4) hmpos.ne'
      _ ≤ m.factorial * (m + 1) ^ m := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right ((m + 1) ^ m) (show 1 ≤ m.factorial from Nat.factorial_pos m)
      _ ≤ n.factorial := by
        rw [hn]
        exact Nat.factorial_mul_pow_le_factorial
  have htwo : 2 * n ≤ 2 ^ n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    rw [pow_succ]
    simpa only [Nat.mul_comm 2 (j + 1)] using
      Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j)))
  have hpoly : 4 * n ^ 2 ≤ 4 ^ n := by
    calc
      4 * n ^ 2 = (2 * n) ^ 2 := by ring
      _ ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left htwo _
      _ = (2 ^ 2) ^ n := by simp only [← pow_mul, Nat.mul_comm n 2]
      _ = 4 ^ n := rfl
  have hC : C ≤ 4 ^ m :=
    hmC.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) m))
  by_contra! h
  have hs : a + 1 ≤ 4 ^ m * (4 ^ n) ^ K :=
    h.trans (Nat.mul_le_mul_right _ hC)
  have ha : a ≤ 4 ^ m * (4 ^ n) ^ K := (Nat.le_succ a).trans hs
  have hupper : n.factorial ≤ (4 ^ (4 * K + 4)) ^ m := by
    calc
      n.factorial = 4 * n ^ 2 * a * (a + 1) := heq
      _ ≤ 4 ^ n * (4 ^ m * (4 ^ n) ^ K) ^ 2 := by
        simpa only [pow_two, Nat.mul_assoc] using
          Nat.mul_le_mul hpoly (Nat.mul_le_mul ha hs)
      _ = (4 ^ (4 * K + 4)) ^ m := by
        simp only [← pow_mul, ← pow_add, hn]
        congr 1
        ring
  exact (not_lt_of_ge hupper) hlower

end FactorialABC

theorem OMA.solution : OMA.R_oeis_a068869_R1_H1_R2.H3 := by
  intro n hn he hs
  obtain ⟨a,ha,h⟩ := (FactorialABC.normalize hn he).mp hs
  refine ⟨a,ha,h,FactorialABC.radical_dvd_primorial h,?_⟩
  intro C K ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (FactorialABC.radical_bound h) K))
    (FactorialABC.lt_succ_of_factorial_eq C K he ht h)
