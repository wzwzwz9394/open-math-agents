import OMAStatements.S_mo_334635
import Mathlib

section
open OMA.S_mo_334635 Algebra.TensorProduct
open MvPolynomial (X aeval algHom_ext)
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_334635.main := by
  intro R _
  have hm {a b c a' b' c' : R} :
      heisMat R a b c * heisMat R a' b' c' = heisMat R (a + a') (b + b') (c + c' + a * b') := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [heisMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨fun _ _ _ _ _ _ => ⟨hm, ?_, ?_, ?_⟩, fun _ _ _ => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hm]; ext r s; fin_cases r <;> fin_cases s <;> simp [heisMat]
  · simp [Matrix.det_fin_three, heisMat]
  · simp only [hm]; congr 1 <;> ring
  · simpa [↓hm, heisMat] using And.intro (congrFun₂ (h 0 1 0) 0 2) (congrFun₂ (h 1 0 0) 0 2)
  · rintro ⟨rfl, rfl⟩ _ _ _; simp [hm, add_comm]
  · intros; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · let P := MvPolynomial (Fin 3) R
    let Δ : P →ₐ[R] P ⊗[R] P :=
      aeval ![X 0 ⊗ₜ 1 + 1 ⊗ₜ X 0, X 1 ⊗ₜ 1 + 1 ⊗ₜ X 1, X 2 ⊗ₜ 1 + X 0 ⊗ₜ X 1 + 1 ⊗ₜ X 2]
    let ε : P →ₐ[R] R := aeval 0
    let S : P →ₐ[R] P := aeval ![-X 0, -X 1, X 0 * X 1 - X 2]
    refine ⟨Δ, ε, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      AlgHom.congr_fun (algHom_ext (f := (Algebra.TensorProduct.assoc R R R P P P).toAlgHom.comp
        ((map Δ (.id R P)).comp Δ)) (g := (map (.id R P) Δ).comp Δ) fun i => ?_),
      fun p => ⟨AlgHom.congr_fun (algHom_ext (f := (Algebra.TensorProduct.lid R P).toAlgHom.comp
        ((map ε (.id R P)).comp Δ)) (g := .id R P) fun i => ?_) p,
        AlgHom.congr_fun (algHom_ext (f := (Algebra.TensorProduct.rid R R P).toAlgHom.comp
        ((map (.id R P) ε).comp Δ)) (g := .id R P) fun i => ?_) p⟩,
      AlgHom.congr_fun (algHom_ext (f := (lmul' R).comp ((map S (.id R P)).comp Δ))
        (g := (Algebra.ofId R P).comp ε) fun i => ?_)⟩
    all_goals (try fin_cases i) <;>
      simp [P, Δ, ε, S, one_def, TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  · intro _ _ u v _ _ _ _ _
    have e1 : (1 + (1 + v) / u) / v = (1 + u + v) / (u * v) := by field_simp; ring
    have e2 : (1 + (1 + u + v) / (u * v)) / ((1 + v) / u) = (1 + u) / v := by field_simp; ring
    have e3 : (1 + (1 + u) / v) / ((1 + u + v) / (u * v)) = u := by field_simp; ring
    have e4 : (1 + u) / ((1 + u) / v) = v := by field_simp
    simp only [mutA2, e1, e2, e3, e4, and_self]
  · intro _ _ x y _ _
    simp only [wallTheta, pow_zero, pow_one]
    ext <;> field_simp <;> ring

end
