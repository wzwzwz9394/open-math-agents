import OMAReductions.R_mo_210576_R1_H2_R1
import Mathlib

-- Credit: @remuonageru

open OMA.R_mo_210576_R1_H2_R1

-- Each vertex sends one unit along a walk to r, including the empty walk at r.
-- The total arriving at r is zero in ZMod 3, leaving net inflow -1 everywhere.
theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1.H1 := by
  classical
  intro V _ G hG hthree
  obtain ⟨r⟩ := hG.nonempty
  let p (x : V) : G.Walk x r := Classical.choice (hG.preconnected x r)
  choose f hskew hsum hsupp _ using fun x => walkFlux (p x)
  refine ⟨fun u v => ∑ x, f x u v, ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    by_contra hn
    apply huv
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra hx
    exact hn ((p x).adj_of_mem_edges (hsupp x u v hx))
  · intro u v
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => hskew x u v
  · intro v
    rw [Finset.sum_comm]
    simp only [hsum, Finset.sum_sub_distrib]
    have hcard := (ZMod.natCast_eq_zero_iff _ 3).2 hthree
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    decide
