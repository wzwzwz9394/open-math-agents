import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
open Polynomial Finset

theorem natDegree_sum_le_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℚ) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem solve_H1 : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro n hn a ha_inj
  dsimp only
  let w : Fin n → ℚ := fun i =>
    ((a i * (a i + 1) : ℤ) : ℚ) ^ n /
      ∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))
  let L : Polynomial ℚ :=
    ∑ i : Fin n, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ))
  change L.natDegree < n ∧
    (∀ i : Fin n,
      L.eval (a i : ℚ) *
        (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
        ((a i * (a i + 1) : ℤ) : ℚ) ^ n) ∧
    (∀ (c x : ℚ), (∀ i : Fin n, x ≠ (a i : ℚ)) →
      ((X - C c) * (∏ i : Fin n, (X - C (a i : ℚ))) + L).eval x =
        (∏ i : Fin n, (x - (a i : ℚ))) *
          (x - c + ∑ i : Fin n, w i / (x - (a i : ℚ))))
  refine ⟨?_, ?_, ?_⟩
  · have hle : L.natDegree ≤ n - 1 := by
      dsimp [L]
      refine natDegree_sum_le_bound Finset.univ _ (n - 1) fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    omega
  · intro i
    have heval : L.eval (a i : ℚ) =
        w i * ∏ j ∈ Finset.univ.erase i, ((a i : ℚ) - (a j : ℚ)) := by
      dsimp [L]
      rw [Polynomial.eval_finset_sum]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      · intro k _ hki
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hzero : (∏ j ∈ Finset.univ.erase k, (X - C (a j : ℚ)).eval (a i : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) (by simp)
        rw [hzero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [heval, mul_assoc, ← Finset.prod_mul_distrib]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ((a i : ℚ) - (a j : ℚ)) * ((a i + a j + 1 : ℤ) : ℚ) =
          ((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ) := by
      intro j _
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm]
    have hden_ne : (∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hqne : a i * (a i + 1) ≠ a j * (a j + 1) := fun h => hji (ha_inj h).symm
      exact sub_ne_zero.mpr fun h => hqne (Int.cast_injective h)
    dsimp [w]
    rw [div_mul_cancel₀ _ hden_ne]
  · intro c x hx
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_eval : (∏ i : Fin n, (X - C (a i : ℚ)).eval x) = ∏ i : Fin n, (x - (a i : ℚ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [hprod_eval]
    have hinterp_eval : L.eval x =
        (∏ i : Fin n, (x - (a i : ℚ))) *
          ∑ i : Fin n, w i / (x - (a i : ℚ)) := by
      dsimp [L]
      rw [Polynomial.eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have herase : (∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ)).eval x) =
          ∏ j ∈ Finset.univ.erase i, (x - (a j : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      rw [herase]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => x - (a j : ℚ)) (Finset.mem_univ i)]
      have hne : x - (a i : ℚ) ≠ 0 := sub_ne_zero.mpr (hx i)
      field_simp [hne]
    rw [hinterp_eval]
    ring

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.solve_H1
