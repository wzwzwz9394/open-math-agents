import OMAStatements.S_oeis_a092028
import Mathlib

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a092028.lean#L4-L26 (via LTS Wiki)
open OMA.S_oeis_a092028 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092028.main := by
  intro n hn
  have hr := Nat.minFac_prime (show n - 1 ≠ 1 by omega)
  have hmem : 1 < (n - 1).minFac ∧ (n - 1).minFac ∣ n ^ (n - 1).minFac - 1 :=
    ⟨hr.one_lt, (Nat.minFac_dvd _).trans (by simpa using Nat.sub_dvd_pow_sub_pow n 1 _)⟩
  suffices h : a n = (n - 1).minFac from ⟨h ▸ hr, h⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro m ⟨hm, h⟩
  have hp := Nat.minFac_prime hm.ne'
  have hd := (Nat.minFac_dvd m).trans h
  have hc : n.Coprime m.minFac := by
    rw [← Nat.coprime_pow_left_iff (by omega : 0 < m)]
    apply Nat.Coprime.of_dvd_right hd
    rw [Nat.coprime_self_sub_right (Nat.one_le_pow _ _ (by omega))]
    simp
  have hg := Nat.dvd_gcd hd (Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hc))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_one_of_lt_minFac
    (Nat.sub_ne_zero_of_lt hp.one_lt) (Nat.sub_one_lt hp.ne_zero), pow_one] at hg
  exact (Nat.minFac_le_of_dvd hp.two_le hg).trans (Nat.minFac_le (by omega))
