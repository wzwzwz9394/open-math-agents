import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @tanaeem-moosa

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1.H1 := by
  intro n p hp hhalf w x hwx hwp
  classical
  have hc := w.isCycle_cycleOf hwx
  have hpow : w.cycleOf x ^ p = 1 := by
    rw [hc.pow_eq_one_iff' (show w.cycleOf x x ≠ x by rwa [w.cycleOf_apply_self])]
    exact (w.cycleOf_pow_apply_self x p).trans hwp
  have hp_mem : p ∈ w.cycleType := by
    rw [Equiv.Perm.cycleType_def]
    refine Multiset.mem_map.mpr ⟨w.cycleOf x,
      w.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hwx), ?_⟩
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [hc.orderOf] at hd
    exact (Nat.dvd_prime hp |>.mp hd).resolve_left (by have := hc.two_le_card_support; omega)
  have hsum : w.cycleType.sum ≤ n := by simpa using w.sum_cycleType_le
  constructor
  · have hpos := Multiset.count_pos.mpr hp_mem
    by_contra h
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (show 2 ≤ w.cycleType.count p by omega))
    rw [hr, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    omega
  · rintro q hq hne ⟨k, rfl⟩
    have hlo := Equiv.Perm.two_le_of_mem_cycleType hq
    have hhi := (Multiset.le_sum_of_mem hq).trans hsum
    have hk : 2 ≤ k := by
      by_contra! hk
      interval_cases k <;> simp_all
    have := Nat.mul_le_mul_left p hk
    omega
