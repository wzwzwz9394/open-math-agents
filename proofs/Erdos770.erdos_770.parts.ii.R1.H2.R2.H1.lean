import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1_H2_R2.H1 := by
  refine ⟨2, fun n hn => ?_⟩
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne1 : 2 ^ n - 1 ≠ 1 := by omega
  set p := (2 ^ n - 1).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hdvd : p ∣ 2 ^ n - 1 := Nat.minFac_dvd _
  refine ⟨p, hp, ?_, ?_⟩
  · have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := by
        have hsub : 2 ^ n - (2 ^ n - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub heven hdvd
      omega
    have hge2 := hp.two_le
    omega
  · obtain ⟨k, hk⟩ := hdvd
    have h2n : 2 ^ n = p * k + 1 := by omega
    rw [h2n, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
