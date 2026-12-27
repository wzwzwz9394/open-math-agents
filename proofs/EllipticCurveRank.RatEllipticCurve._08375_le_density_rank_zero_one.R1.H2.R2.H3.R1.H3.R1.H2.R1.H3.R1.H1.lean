import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1

open Matrix
open Rat (castHom)
open scoped BigOperators

private abbrev Var := (Fin 5 × Fin 5) ⊕ (Fin 5 × Fin 5)
private abbrev Poly := MvPolynomial Var ℚ

private noncomputable def G1Poly : Matrix (Fin 5) (Fin 5) Poly :=
  fun i j => MvPolynomial.X (Sum.inl (i, j))

private noncomputable def G2Poly : Matrix (Fin 5) (Fin 5) Poly :=
  fun i j => MvPolynomial.X (Sum.inr (i, j))

private def mat1 {K : Type*} (x : Var → K) : Matrix (Fin 5) (Fin 5) K :=
  fun i j => x (Sum.inl (i, j))

private def mat2 {K : Type*} (x : Var → K) : Matrix (Fin 5) (Fin 5) K :=
  fun i j => x (Sum.inr (i, j))

private lemma aeval_C_eq_castHom {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (x : Var → K) (q : ℚ) :
    MvPolynomial.aeval x (MvPolynomial.C q) = castHom K q := by
  rw [MvPolynomial.aeval_C]
  exact RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ K) (castHom K)) q

private lemma map_G1Poly {K : Type*} [Field K] [Algebra ℚ K] (x : Var → K) :
    G1Poly.map (MvPolynomial.aeval x) = mat1 x := by
  ext i j
  simp [G1Poly, mat1]

private lemma map_G2Poly {K : Type*} [Field K] [Algebra ℚ K] (x : Var → K) :
    G2Poly.map (MvPolynomial.aeval x) = mat2 x := by
  ext i j
  simp [G2Poly, mat2]

private lemma aeval_det_poly {K : Type*} [Field K] [Algebra ℚ K] (x : Var → K) :
    MvPolynomial.aeval x (G1Poly.det * G2Poly.det ^ 2 - 1) =
      (mat1 x).det * (mat2 x).det ^ 2 - 1 := by
  simp only [map_sub, map_mul, map_pow, map_one]
  have h1 : MvPolynomial.aeval x G1Poly.det = (mat1 x).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_G1Poly]
  have h2 : MvPolynomial.aeval x G2Poly.det = (mat2 x).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_G2Poly]
  rw [h1, h2]

private lemma aeval_act_poly {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (x : Var → K) (i a b : Fin 5) :
    MvPolynomial.aeval x
      (((∑ j : Fin 5, G1Poly i j • (G2Poly * (u j).map MvPolynomial.C * G2Polyᵀ)) :
        Matrix (Fin 5) (Fin 5) Poly) a b -
        MvPolynomial.C (v i a b)) =
      ((∑ j : Fin 5, (mat1 x) i j • ((mat2 x) * (u j).map (castHom K) * (mat2 x)ᵀ)) :
        Matrix (Fin 5) (Fin 5) K) a b -
        castHom K (v i a b) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, smul_eq_mul, map_sub, map_sum, map_mul, G1Poly, G2Poly,
    MvPolynomial.aeval_X, mat1, mat2, aeval_C_eq_castHom]

theorem main_proof :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1]
  intro u v ⟨⟨g1, g2⟩, hdet, hact⟩
  let pDet : Poly := G1Poly.det * G2Poly.det ^ 2 - 1
  let pAct (i a b : Fin 5) : Poly :=
    ((∑ j : Fin 5, G1Poly i j • (G2Poly * (u j).map MvPolynomial.C * G2Polyᵀ)) :
      Matrix (Fin 5) (Fin 5) Poly) a b -
      MvPolynomial.C (v i a b)
  let S : Set Poly :=
    {pDet} ∪ Set.range (fun t : Fin 5 × Fin 5 × Fin 5 => pAct t.1 t.2.1 t.2.2)
  let I : Ideal Poly := Ideal.span S
  let xC : Var → ℂ := Sum.elim (fun p => g1.1 p.1 p.2) (fun p => g2.1 p.1 p.2)
  have hmat1C : mat1 xC = g1.1 := by ext i j; rfl
  have hmat2C : mat2 xC = g2.1 := by ext i j; rfl
  have hxC : xC ∈ MvPolynomial.zeroLocus ℂ I := by
    rw [MvPolynomial.zeroLocus_span]
    intro p hp
    rcases hp with rfl | ⟨⟨i, a, b⟩, rfl⟩
    · rw [aeval_det_poly, hmat1C, hmat2C]
      have hdetC : g1.1.det * g2.1.det ^ 2 = 1 := by
        simpa [Units.val_mul, Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply]
          using congrArg Units.val hdet
      exact sub_eq_zero.mpr hdetC
    · rw [aeval_act_poly, hmat1C, hmat2C]
      have hi := congrFun hact i
      have hab := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M a b) hi
      simp only [Matrix.map_apply] at hab
      exact sub_eq_zero.mpr hab
  have h1_not_rad : (1 : Poly) ∉ I.radical := by
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    have hzero := hxC (1 : Poly) hn
    rw [map_one] at hzero
    exact one_ne_zero hzero
  have hnonempty : (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hrad := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℚ) (K := AlgebraicClosure ℚ) I
    rw [hempty, MvPolynomial.vanishingIdeal_empty] at hrad
    have h1mem : (1 : Poly) ∈ I.radical := by
      rw [← hrad]
      trivial
    exact h1_not_rad h1mem
  obtain ⟨xQ, hxQ⟩ := hnonempty
  have hdetQ : (mat1 xQ).det * (mat2 xQ).det ^ 2 = 1 := by
    have hp : pDet ∈ I := Ideal.subset_span (Set.mem_union_left _ (Set.mem_singleton pDet))
    have hz := hxQ pDet hp
    rw [aeval_det_poly] at hz
    exact sub_eq_zero.mp hz
  have hunit1 : IsUnit (mat1 xQ).det :=
    isUnit_iff_ne_zero.mpr fun h => by rw [h, zero_mul] at hdetQ; exact zero_ne_one hdetQ
  have hunit2 : IsUnit (mat2 xQ).det :=
    isUnit_iff_ne_zero.mpr fun h => by rw [h, zero_pow (by decide), mul_zero] at hdetQ; exact zero_ne_one hdetQ
  let g1Q : GL (Fin 5) (AlgebraicClosure ℚ) := Matrix.nonsingInvUnit (mat1 xQ) hunit1
  let g2Q : GL (Fin 5) (AlgebraicClosure ℚ) := Matrix.nonsingInvUnit (mat2 xQ) hunit2
  refine ⟨(g1Q, g2Q), ?_, ?_⟩
  · apply Units.ext
    simpa [g1Q, g2Q, Matrix.nonsingInvUnit, Matrix.GeneralLinearGroup.val_det_apply] using hdetQ
  · funext i
    ext a b
    have hp : pAct i a b ∈ I :=
      Ideal.subset_span (Set.mem_union_right _ ⟨(i, a, b), rfl⟩)
    have hz := hxQ (pAct i a b) hp
    rw [aeval_act_poly] at hz
    have heq := sub_eq_zero.mp hz
    simpa [g1Q, g2Q, Matrix.nonsingInvUnit] using heq

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1.main_proof
