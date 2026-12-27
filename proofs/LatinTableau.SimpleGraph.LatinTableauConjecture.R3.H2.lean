import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3
import Mathlib

-- Credit: @jmillertasirio
/-! Disjoint color classes witness the bound on the partial sums. -/

open LatinTableau SimpleGraph

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3.H2 := by
  intro μ C k
  let f : Fin k → Set μ.Cell := fun i => C.colorClass i.val
  have hdis : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (Fin.ext ((show C x = i.val from hx).symm.trans hy))
  apply le_csSup
  · refine ⟨(Set.univ : Set μ.Cell).ncard, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _)
  refine ⟨f, fun i => C.isIndepSet_colorClass _, ?_⟩
  rw [Set.ncard_iUnion_of_finite (fun i => (f i).toFinite) hdis,
    finsum_eq_sum_of_fintype]
  simpa only [f, Nat.Iio_eq_range] using
    (Fin.sum_univ_eq_sum_range (fun j => (C.colorClass j).ncard) k)
