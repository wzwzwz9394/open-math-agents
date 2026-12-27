import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open NumberField

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro F L _ _ _ _ _ _ hnormal σ
  let K := IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[ℚ] F))
  letI : Normal K L := hnormal
  let τ : F ≃ₐ[K] F :=
    { σ.toRingEquiv with
      commutes' := fun x => (IntermediateField.mem_fixedField_iff (⊤ : Subgroup (F ≃ₐ[ℚ] F)) (x : F)).mp x.prop
        σ (Subgroup.mem_top σ) }
  refine ⟨(τ.liftNormal L).restrictScalars ℚ, ?_⟩
  exact τ.liftNormal_commutes L
