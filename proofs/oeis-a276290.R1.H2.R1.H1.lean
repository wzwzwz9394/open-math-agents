import OMAReductions.R_oeis_a276290_R1_H2_R1
import Mathlib

open OMA.S_oeis_a276290

theorem OMA.solution : OMA.R_oeis_a276290_R1_H2_R1.H1 := by
  intro q hq hne2 k hk1 hk2
  have hq2 := hq.two_le
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact absurd rfl hne2
    · exact h
  have hTq : T q = (3 * q + 1) / 2 := by
    unfold T
    rw [if_neg (by omega)]
  interval_cases k
  · simpa only [Function.iterate_one, hTq] using (by omega : (3 * q + 1) / 2 ≠ q)
  · change T (T q) ≠ q
    rw [hTq]
    set u := (3 * q + 1) / 2
    have hu_eq : 2 * u = 3 * q + 1 := by omega
    unfold T
    by_cases hev : u % 2 = 0
    · rw [if_pos hev]
      have hd : 2 * (u / 2) = u := by omega
      omega
    · rw [if_neg hev]
      have hd : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
      omega
