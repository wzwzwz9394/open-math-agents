import OMAReductions.R_OeisA243512_conjecture_R2_H2_R1

open Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2_H2_R1.H2 := by
  intro n h m p e hm hp hpm he eqn
  by_cases ht : 1 < e
  · exact Or.inl ht
  right
  by_contra hps
  have heq : e = 1 := by omega
  subst e
  have hg : p.gcd (σ 1 m) = 1 := (hp.coprime_iff_not_dvd.mpr hps).gcd_eq_one
  apply h m p hm hp hpm hps
  simpa [sum_range_succ, hg, Nat.add_comm 1 p] using eqn
