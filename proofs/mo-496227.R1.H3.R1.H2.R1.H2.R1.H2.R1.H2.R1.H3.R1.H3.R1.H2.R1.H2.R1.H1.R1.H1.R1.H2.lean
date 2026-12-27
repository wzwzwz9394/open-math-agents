import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open private qCoeffs HeckeThrough from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2
private noncomputable def coeffPoly {k d : ℕ}
    (b : Module.Basis (Fin d) ℂ (LevelOneCuspForm k)) (n : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∑ i, MvPolynomial.C (fourierCoefficient (b i) n) * MvPolynomial.X i

private theorem eval_coeffPoly {k d : ℕ}
    (b : Module.Basis (Fin d) ℂ (LevelOneCuspForm k)) (f : LevelOneCuspForm k) (n : ℕ) :
    MvPolynomial.eval (b.equivFun f) (coeffPoly b n) = fourierCoefficient f n := by
  have h := congrFun (congrArg (qCoeffs k) (b.sum_equivFun f)) n
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  change (∑ i, b.equivFun f i * fourierCoefficient (b i) n) = fourierCoefficient f n at h
  simpa [coeffPoly, mul_comm] using h

private noncomputable def heckePoly {k d : ℕ}
    (b : Module.Basis (Fin d) ℂ (LevelOneCuspForm k)) (m n : ℕ) : MvPolynomial (Fin d) ℂ :=
  coeffPoly b m * coeffPoly b n -
    ∑ r ∈ (Nat.gcd m n).divisors, MvPolynomial.C ((r : ℂ) ^ (k - 1)) *
      coeffPoly b (m * n / r ^ 2)

private theorem eval_heckePoly {k d : ℕ}
    (b : Module.Basis (Fin d) ℂ (LevelOneCuspForm k)) (f : LevelOneCuspForm k) (m n : ℕ) :
    MvPolynomial.eval (b.equivFun f) (heckePoly b m n) = 0 ↔
      fourierCoefficient f m * fourierCoefficient f n =
        ∑ r ∈ (Nat.gcd m n).divisors, (r : ℂ) ^ (k - 1) *
          fourierCoefficient f (m * n / r ^ 2) := by
  simp only [heckePoly, map_sub, map_mul, map_sum, MvPolynomial.eval_C, eval_coeffPoly, sub_eq_zero]

private theorem finite_hecke_test (k : ℕ) [Module.Finite ℂ (LevelOneCuspForm k)] :
    ∃ B : ℕ, ∀ f : LevelOneCuspForm k, fourierCoefficient f 1 = 1 →
      HeckeThrough f B → IsNormalizedHeckeEigenform f := by
  let d := Module.finrank ℂ (LevelOneCuspForm k)
  let b := Module.finBasis ℂ (LevelOneCuspForm k)
  let R := MvPolynomial (Fin d) ℂ
  let equations (B : ℕ) : Set R :=
    {P | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≤ B ∧ n ≤ B ∧ P = heckePoly b m n}
  let ideals : ℕ →o Submodule R R :=
    ⟨fun B ↦ Ideal.span (equations B), fun A B hAB ↦ Ideal.span_mono (by
      rintro _ ⟨m, n, hm, hn, hmA, hnA, rfl⟩
      exact ⟨m, n, hm, hn, hmA.trans hAB, hnA.trans hAB, rfl⟩)⟩
  obtain ⟨B, hB⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ideals
  refine ⟨B, fun f hf hTest ↦ ⟨hf, ?_⟩⟩
  let e : R →+* ℂ := MvPolynomial.eval (b.equivFun f)
  have hvanish : Ideal.span (equations B) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨m, n, hm, hn, hmB, hnB, rfl⟩
    exact RingHom.mem_ker.mpr ((eval_heckePoly b f m n).mpr (hTest m n hm hn hmB hnB))
  intro m n hm hn
  let A := max B (max m n)
  have hmem : heckePoly b m n ∈ ideals A := Ideal.subset_span
    ⟨m, n, hm, hn, le_trans (le_max_left m n) (le_max_right B _),
      le_trans (le_max_right m n) (le_max_right B _), rfl⟩
  rw [← hB A (le_max_left B _)] at hmem
  exact (eval_heckePoly b f m n).mp (RingHom.mem_ker.mp (hvanish hmem))

theorem solve : H2 := by
  intro k hk
  letI := Module.finite_of_finrank_pos (R := ℂ) (M := LevelOneCuspForm k) (by omega)
  exact finite_hecke_test k

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.solve
