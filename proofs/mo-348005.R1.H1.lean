import OMAReductions.R_mo_348005_R1


private lemma not_prime_of_dvd_gt {m p : ℕ} (hp1 : 1 < p) (hpm : p < m) (hdvd : p ∣ m) :
    ¬ m.Prime := by
  intro hmp
  have hEq := (hmp.dvd_iff_eq (by omega)).mp hdvd
  omega

theorem OMA.solution : OMA.R_mo_348005_R1.H1 := by
  intro n hn1 hn6
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd1 : 2 ∣ (9 * 1).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 2 ∣ (1 : ℕ).factorial + 1 := by decide
    have hgt : 2 < (9 * 1).factorial + ((1 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 1)
      omega
    have hsum : (9 * 1).factorial + (1 : ℕ).factorial + 1 =
        (9 * 1).factorial + ((1 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 2) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
  · have hd1 : 3 ∣ (9 * 2).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 3 ∣ (2 : ℕ).factorial + 1 := by decide
    have hgt : 3 < (9 * 2).factorial + ((2 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 2)
      omega
    have hsum : (9 * 2).factorial + (2 : ℕ).factorial + 1 =
        (9 * 2).factorial + ((2 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 3) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
  · have hd1 : 7 ∣ (9 * 3).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 7 ∣ (3 : ℕ).factorial + 1 := by decide
    have hgt : 7 < (9 * 3).factorial + ((3 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 3)
      omega
    have hsum : (9 * 3).factorial + (3 : ℕ).factorial + 1 =
        (9 * 3).factorial + ((3 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 7) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
  · have hd1 : 5 ∣ (9 * 4).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 5 ∣ (4 : ℕ).factorial + 1 := by decide
    have hgt : 5 < (9 * 4).factorial + ((4 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 4)
      omega
    have hsum : (9 * 4).factorial + (4 : ℕ).factorial + 1 =
        (9 * 4).factorial + ((4 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 5) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
  · have hd1 : 11 ∣ (9 * 5).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 11 ∣ (5 : ℕ).factorial + 1 := by decide
    have hgt : 11 < (9 * 5).factorial + ((5 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 5)
      omega
    have hsum : (9 * 5).factorial + (5 : ℕ).factorial + 1 =
        (9 * 5).factorial + ((5 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 11) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
  · have hd1 : 7 ∣ (9 * 6).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have hd2 : 7 ∣ (6 : ℕ).factorial + 1 := by decide
    have hgt : 7 < (9 * 6).factorial + ((6 : ℕ).factorial + 1) := by
      have := Nat.self_le_factorial (9 * 6)
      omega
    have hsum : (9 * 6).factorial + (6 : ℕ).factorial + 1 =
        (9 * 6).factorial + ((6 : ℕ).factorial + 1) := by omega
    rw [hsum]
    exact not_prime_of_dvd_gt (p := 7) (by norm_num) hgt (Nat.dvd_add hd1 hd2)
