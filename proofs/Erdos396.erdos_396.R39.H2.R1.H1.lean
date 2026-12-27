import OMAReductions.R_Erdos396_erdos_396_R39_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39_H2_R1.H1 := by
  intro k n p hkn hp _ hd
  calc
    _ ≤ ∑ _i ∈ range (k + 1), (k + 1) := by
      apply sum_le_sum
      intro i hi
      have hik := mem_range.mp hi
      by_contra! h
      have ha : p ^ (k + 1) ∣ n + 1 :=
        dvd_trans (pow_dvd_pow p (by nlinarith : k + 1 ≤ (k + 1) * (k + 1))) hd
      have hb : p ^ (k + 1) ∣ n - i :=
        dvd_trans (pow_dvd_pow p h.le) (Nat.ordProj_dvd _ _)
      have hc : p ^ (k + 1) ∣ i + 1 := by
        rw [show i + 1 = n + 1 - (n - i) by omega]
        exact Nat.dvd_sub ha hb
      have hu := Nat.le_of_dvd (Nat.succ_pos i) hc
      have hl : k + 1 < p ^ (k + 1) :=
        (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
      omega
    _ = _ := by simp
