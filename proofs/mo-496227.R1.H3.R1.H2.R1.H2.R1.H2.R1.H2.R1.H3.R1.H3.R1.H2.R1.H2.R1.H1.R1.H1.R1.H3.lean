import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1 MatrixGroups
open private qCoeffs from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3
private theorem independent_of_eigenvalues {I J V : Type*} [AddCommGroup V]
    [Module ℂ V] (v : I → V) (T : J → Module.End ℂ V) (a : I → J → ℂ)
    (hv : ∀ i, v i ≠ 0) (ha : Function.Injective a)
    (hT : ∀ i m, T m (v i) = a i m • v i) :
    LinearIndependent ℂ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro c hc
    have cancel (j : I) (hj : j ∈ s) : c j = 0 := by
      have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
      obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun e ↦ hji (ha e))
      have htrans : (∑ l ∈ insert i s, (c l * (a l m - a i m)) • v l) = 0 := by
        calc
          _ = T m (∑ l ∈ insert i s, c l • v l) -
              a i m • (∑ l ∈ insert i s, c l • v l) := by
            simp only [map_sum, map_smul, hT, Finset.smul_sum, ← Finset.sum_sub_distrib,
              mul_sub, sub_smul, smul_smul, mul_comm]
          _ = 0 := by rw [hc, map_zero, smul_zero, sub_zero]
      rw [Finset.sum_insert hi, sub_self, mul_zero, zero_smul, zero_add] at htrans
      exact (mul_eq_zero.mp (ih _ htrans j hj)).resolve_right (sub_ne_zero.mpr hm)
    have hci : c i = 0 := by
      rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun j hj ↦ by rw [cancel j hj, zero_smul]),
        add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv i)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hci
    · exact cancel j hj

private theorem qCoeffs_injective (k : ℕ) : Function.Injective (qCoeffs k) := by
  intro f g h
  have hz : qCoeffs k (f - g) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply CuspForm.toModularFormₗ_injective
  rw [map_zero]
  apply (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL _).mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact congrFun hz n

private noncomputable def hecke (k m : ℕ) : Module.End ℂ (ℕ → ℂ) where
  toFun a n := if n = 0 then 0 else
    ∑ d ∈ (Nat.gcd (m + 1) n).divisors, (d : ℂ) ^ (k - 1) * a ((m + 1) * n / d ^ 2)
  map_add' a b := by
    funext n
    by_cases hn : n = 0 <;> simp [hn, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext n
    by_cases hn : n = 0 <;> simp [hn, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem finite_normalized (k : ℕ) [Module.Finite ℂ (LevelOneCuspForm k)] :
    Finite {f : LevelOneCuspForm k // IsNormalizedHeckeEigenform f} := by
  let I := {f : LevelOneCuspForm k // IsNormalizedHeckeEigenform f}
  let v (f : I) := qCoeffs k f.val
  let a (f : I) (m : ℕ) := v f (m + 1)
  have hz (f : I) : v f 0 = 0 := CuspFormClass.qExpansion_coeff_zero f.val
    one_pos one_mem_strictPeriods_SL
  have hv (f : I) : v f ≠ 0 := by
    intro h
    have h1 : v f 1 = 1 := f.property.1
    rw [h] at h1
    exact zero_ne_one h1
  have ha : Function.Injective a := by
    intro f g h
    apply Subtype.ext
    apply qCoeffs_injective k
    change v f = v g
    funext n
    cases n with
    | zero => rw [hz, hz]
    | succ n => exact congrFun h n
  have hT (f : I) (m : ℕ) : hecke k m (v f) = a f m • v f := by
    funext n
    by_cases hn : n = 0
    · subst n
      change _ = a f m * v f 0
      simp [hecke, hz]
    · change (hecke k m).toFun (v f) n =
        fourierCoefficient f.val (m + 1) * fourierCoefficient f.val n
      exact (if_neg hn).trans (f.property.2 _ _ (Nat.succ_pos _) (Nat.pos_of_ne_zero hn)).symm
  have h := independent_of_eigenvalues v (hecke k) a hv ha hT
  have hforms : LinearIndependent ℂ ((↑) : I → LevelOneCuspForm k) :=
    h.of_comp (qCoeffs k)
  exact hforms.finite

theorem solve : H3 := by
  intro k hk
  letI := Module.finite_of_finrank_pos (R := ℂ) (M := LevelOneCuspForm k) (by omega)
  exact finite_normalized k

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3.solve
