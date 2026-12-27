import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Distinct monic linear factors of a nonzero integer polynomial split off
-- together, and they drop the degree by exactly their number.

open scoped BigOperators Polynomial

namespace OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2

open Polynomial

theorem split (n : ℕ) (a : Fin n → ℤ) (ha : Function.Injective a) (S : ℤ[X]) (hS : S ≠ 0)
    (hdvd : ∀ i, (X - C (a i)) ∣ S) :
    ∃ T : ℤ[X], T ≠ 0 ∧ S = T * ∏ i, (X - C (a i)) ∧ T.natDegree + n = S.natDegree := by
  classical
  have hnodup : ((Finset.univ : Finset (Fin n)).val.map a).Nodup :=
    Finset.univ.nodup.map ha
  have hsub : ((Finset.univ : Finset (Fin n)).val.map a) ≤ S.roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [Polynomial.mem_roots hS]
    exact Polynomial.dvd_iff_isRoot.1 (hdvd i)
  have hPdvd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hS _).2 hsub
  have hPeq : ((((Finset.univ : Finset (Fin n)).val.map a).map fun x => X - C x).prod)
      = ∏ i, (X - C (a i)) := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [hPeq] at hPdvd
  obtain ⟨T, hT⟩ := hPdvd
  have hmon : (∏ i, (X - C (a i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hP0 : (∏ i, (X - C (a i))) ≠ 0 := hmon.ne_zero
  have hPdeg : (∏ i, (X - C (a i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]
    simp
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, mul_zero] at hT
    exact hS hT
  refine ⟨T, hT0, by rw [hT, mul_comm], ?_⟩
  have hdeg : (( ∏ i, (X - C (a i))) * T).natDegree
      = (∏ i, (X - C (a i))).natDegree + T.natDegree := natDegree_mul hP0 hT0
  rw [hT, hdeg, hPdeg]
  omega

end OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z hz S hS hdvd
  have ha : Function.Injective fun i : Fin 49 => ((z i : ℕ) : ℤ) := by
    intro i j h
    have h2 : ((z i : ℕ) : ℤ) = ((z j : ℕ) : ℤ) := h
    exact hz (by exact_mod_cast h2)
  exact OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2.split
    49 _ ha S hS hdvd
