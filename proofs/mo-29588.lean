import OMAStatements.S_mo_29588
import Mathlib

open PowerSeries hiding mk
open TensorProduct IsLocalRing Submodule.Quotient

private abbrev D := ℚ⟦X⟧⟦X⟧
private abbrev R := D⟦X⟧

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29588.main) := by
  intro H
  let : Algebra R D := constantCoeff.toAlgebra
  have : IsLocalHom (algebraMap R D) := ⟨fun _ => isUnit_iff_constantCoeff.2⟩
  have hs (r : R) (d : D) : r • d = constantCoeff r * d := rfl
  let x : R := C X
  let y : R := C (C X)
  have hq {a b : D} : (mk a : D ⧸ (LinearMap.lsmul R D x).range) = mk b ↔
      constantCoeff (a - b) = 0 :=
    (Submodule.Quotient.eq _).trans <| by
      rw [← X_dvd_iff, dvd_iff_exists_eq_mul_right]; simp [hs, x, eq_comm]
  simpa using congrArg (TensorProduct.lid R D) (H R D D R
      ⟨⟨x, by simp [x, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]⟩,
       ⟨y, by simp [y, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]⟩,
       by simpa [hs, x] using mul_right_injective₀ X_ne_zero,
       by
         rintro ⟨a⟩ ⟨b⟩ h
         exact hq.2 <| by simpa [hs, y, ← mul_sub, X_ne_zero] using hq.1 h,
       ⟨mk (mk 1), 0, fun h => by
         obtain ⟨⟨p⟩, hp⟩ := (mk_eq_zero _).1 h
         simpa [hs, y] using congrArg constantCoeff (hq.1 hp)⟩⟩
      (fun _ h => h.1) X (IsRegular.of_ne_zero X_ne_zero)
      (a₁ := 1 ⊗ₜ 1) (a₂ := 0) (by simp [← tmul_smul, hs]))
