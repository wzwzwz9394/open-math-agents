import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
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

theorem sum_lagrange_top_pow (n : ℕ) (p : Fin (n + 1) → ℚ) (hp : Function.Injective p) :
    ∑ k : Fin (n + 1), (p k) ^ n / ∏ l ∈ Finset.univ.erase k, (p k - p l) = 1 := by
  classical
  let f : Polynomial ℚ := X ^ n
  have hf_deg : f.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    dsimp [f]
    rw [Polynomial.degree_X_pow]
    simp only [Fintype.card_fin]
    exact_mod_cast (by omega : n < n + 1)
  have heq := Lagrange.eq_interpolate (s := Finset.univ) (v := p) (f := f) hp.injOn hf_deg
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff n) heq
  have hrhs : f.coeff n = 1 := by dsimp [f]; simp
  rw [hrhs, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hfeval : f.eval (p k) = (p k) ^ n := by dsimp [f]; simp
  rw [hfeval, div_eq_mul_inv]
  congr 1
  have hdeg : (Lagrange.basis Finset.univ p k).natDegree = n := by
    rw [Lagrange.natDegree_basis hp.injOn (Finset.mem_univ k)]
    simp
  have hlc : (Lagrange.basis Finset.univ p k).coeff n =
      (Lagrange.basis Finset.univ p k).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg]
  rw [hlc, Lagrange.basis, Polynomial.leadingCoeff_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hne : p k ≠ p l := fun h => (Finset.mem_erase.mp hl).1 (hp h).symm
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

theorem solve_H1 : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro n hn r hr_inj
  dsimp only
  let p : Fin (n + 1) → ℚ := fun k => ((r k * (r k + 1) : ℤ) : ℚ)
  have hp_inj : Function.Injective p := fun k l hkl => hr_inj (Int.cast_injective hkl)
  let u : Fin (n + 1) → ℚ := fun k =>
    (p k) ^ n / ∏ l ∈ Finset.univ.erase k, (p k - p l)
  let N : Polynomial ℚ :=
    ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
  change N.Monic ∧
    N.natDegree = n ∧
    (∀ k : Fin (n + 1),
      N.eval (r k : ℚ) *
        (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) =
        ((r k * (r k + 1) : ℤ) : ℚ) ^ n) ∧
    (∀ x : ℚ, (∀ k : Fin (n + 1), x ≠ (r k : ℚ)) →
      N.eval x =
        (∏ k : Fin (n + 1), (x - (r k : ℚ))) *
          ∑ k : Fin (n + 1), u k / (x - (r k : ℚ)))
  have hN_deg_le : N.natDegree ≤ n := by
    dsimp [N]
    refine natDegree_sum_le_bound Finset.univ _ n fun k _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hN_coeff : N.coeff n = 1 := by
    dsimp [N]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ k : Fin (n + 1),
        (C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).coeff n = u k := by
      intro k
      rw [Polynomial.coeff_C_mul]
      let Q : Polynomial ℚ := ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
      have hQm : Q.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _
      have hQd : Q.natDegree = n := by
        dsimp [Q]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _]
        simp_rw [Polynomial.natDegree_X_sub_C]
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hQc : Q.coeff n = 1 := by rw [← hQd]; exact hQm.leadingCoeff
      rw [hQc, mul_one]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    exact sum_lagrange_top_pow n p hp_inj
  have hN_deg : N.natDegree = n :=
    le_antisymm hN_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hN_coeff]; norm_num))
  have hN_monic : N.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hN_deg, hN_coeff]
  refine ⟨hN_monic, hN_deg, ?_, ?_⟩
  · intro k
    have heval : N.eval (r k : ℚ) =
        u k * ∏ l ∈ Finset.univ.erase k, ((r k : ℚ) - (r l : ℚ)) := by
      dsimp [N]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun l _ => ?_
        simp
      · intro m _ hmk
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hzero : (∏ l ∈ Finset.univ.erase m, (X - C (r l : ℚ)).eval (r k : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hmk, Finset.mem_univ k⟩) (by simp)
        rw [hzero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [heval, mul_assoc, ← Finset.prod_mul_distrib]
    have hterm : ∀ l ∈ Finset.univ.erase k,
        ((r k : ℚ) - (r l : ℚ)) * ((r k + r l + 1 : ℤ) : ℚ) = p k - p l := by
      intro l _
      dsimp [p]
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm]
    have hden_ne : (∏ l ∈ Finset.univ.erase k, (p k - p l)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      exact sub_ne_zero.mpr fun h => hlk (hp_inj h).symm
    dsimp [u]
    rw [div_mul_cancel₀ _ hden_ne]
  · intro x hx
    dsimp [N]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have herase : (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ)).eval x) =
        ∏ l ∈ Finset.univ.erase k, (x - (r l : ℚ)) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      simp
    rw [herase]
    rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin (n + 1) => x - (r l : ℚ)) (Finset.mem_univ k)]
    have hne : x - (r k : ℚ) ≠ 0 := sub_ne_zero.mpr (hx k)
    field_simp [hne]

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.solve_H1
