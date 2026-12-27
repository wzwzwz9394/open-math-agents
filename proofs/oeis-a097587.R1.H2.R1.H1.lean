import OMAReductions.R_oeis_a097587_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a097587_R1_H2_R1.H1 := by
  intro n m _ hm_prime hgt _ hsieve
  set pn := Nat.nth Nat.Prime (n - 1)
  set P := primorial pn + m
  have hP_ge2 : 2 ≤ P := by
    have := hm_prime.two_le
    dsimp [P]
    omega
  by_contra hnot_prime
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ P := Nat.minFac_dvd P
  have hq_sq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnot_prime
  by_cases hq_le : q ≤ pn
  · have hq_mem : q ∈ Finset.filter Nat.Prime (Finset.range (pn + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hq_prim : q ∣ primorial pn := Finset.dvd_prod_of_mem _ hq_mem
    have hq_m : q ∣ m := (Nat.dvd_add_right hq_prim).mp hq_dvd
    have hqm_eq : q = m := (hm_prime.eq_one_or_self_of_dvd q hq_m).resolve_left hq.ne_one
    omega
  · exact hsieve q hq (by omega) hq_sq hq_dvd
