import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
The normalized contact root vectors give commuting Weyl pairs.
-/

open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open private Sp U rootMat gradeMat root grading image bracket upperRoot shiftRoot
  contactPosition contactDerivative posCoordinate diffCoordinate WeylSystem PairCentralizer
  from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.P_mo_365710_R1_H4_R1_H3_R1_H1

theorem root_upper {K : Type} [Field K] {m : ℕ} (i : Fin m) :
    ⁅root (K := K) (0 : Fin (m + 1)), upperRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  change rootMat (K := K) (0 : Fin (m + 1)) * (upperRoot (K := K) i).val -
    (upperRoot (K := K) i).val * rootMat (K := K) 0 = 0
  simp [rootMat, upperRoot, fromBlocks_multiply]

theorem root_shift {K : Type} [Field K] {m : ℕ} (i : Fin m) :
    ⁅root (K := K) (0 : Fin (m + 1)), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  change rootMat (K := K) (0 : Fin (m + 1)) * (shiftRoot (K := K) i).val -
    (shiftRoot (K := K) i).val * rootMat (K := K) 0 = 0
  simp [rootMat, shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero i, Ne.symm (Fin.succ_ne_zero i)]

theorem upper_upper {K : Type} [Field K] {m : ℕ} (i j : Fin m) :
    ⁅upperRoot (K := K) i, upperRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  change (upperRoot (K := K) i).val * (upperRoot (K := K) j).val -
    (upperRoot (K := K) j).val * (upperRoot (K := K) i).val = 0
  simp [upperRoot, fromBlocks_multiply]

theorem shift_shift {K : Type} [Field K] {m : ℕ} (i j : Fin m) :
    ⁅shiftRoot (K := K) i, shiftRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  change (shiftRoot (K := K) i).val * (shiftRoot (K := K) j).val -
    (shiftRoot (K := K) j).val * (shiftRoot (K := K) i).val = 0
  simp [shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

theorem shift_upper {K : Type} [Field K] [CharZero K] {m : ℕ} (i j : Fin m) :
    ⁅shiftRoot (K := K) i, upperRoot (K := K) j⁆ =
      if i = j then root (K := K) (0 : Fin (m + 1)) else 0 := by
  apply Subtype.ext
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    change (shiftRoot (K := K) i).val * (upperRoot (K := K) i).val -
      (upperRoot (K := K) i).val * (shiftRoot (K := K) i).val = rootMat (K := K) 0
    rw [sub_eq_add_neg]
    simp [shiftRoot, upperRoot, rootMat, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_add, mul_add, add_mul, Fin.succ_ne_zero i, Ne.symm (Fin.succ_ne_zero i),
      ← Matrix.single_add, half_add_half]
  · simp only [if_neg hij]
    change (shiftRoot (K := K) i).val * (upperRoot (K := K) j).val -
      (upperRoot (K := K) j).val * (shiftRoot (K := K) i).val = 0
    simp [shiftRoot, upperRoot, fromBlocks_multiply, mul_add, add_mul, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), (Fin.succ_injective m).ne hij,
      (Fin.succ_injective m).ne (Ne.symm hij)]

theorem grade_upper {K : Type} [Field K] [CharZero K] {m : ℕ} (i : Fin m) :
    ⁅grading K (m + 1), upperRoot (K := K) i⁆ = upperRoot (K := K) i := by
  apply Subtype.ext
  change gradeMat K (m + 1) * (upperRoot (K := K) i).val - (upperRoot (K := K) i).val * gradeMat K (m + 1) = _
  simpa [upperRoot] using gradeBlocks (K := K) 0
    (Matrix.single 0 i.succ 1 + Matrix.single i.succ 0 1) 0 0

theorem grade_shift {K : Type} [Field K] [CharZero K] {m : ℕ} (i : Fin m) :
    ⁅grading K (m + 1), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  change gradeMat K (m + 1) * (shiftRoot (K := K) i).val - (shiftRoot (K := K) i).val * gradeMat K (m + 1) = 0
  simpa [shiftRoot] using gradeBlocks (K := K) (Matrix.single 0 i.succ (2 : K)⁻¹)
    0 0 (-Matrix.single i.succ 0 (2 : K)⁻¹)

theorem contactPairs {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1) →ₐ[K] D) (hf : Function.Injective f) :
    WeylSystem (contactPosition f) (contactDerivative f) ∧
      (∀ i, contactPosition f i ∈ PairCentralizer (posCoordinate f 0) (diffCoordinate f 0)) ∧
      ∀ i, contactDerivative f i ∈ PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) := by
  let x := posCoordinate f 0
  let h := image f (grading K (m + 1))
  let a (i : Fin m) := image f (shiftRoot (K := K) i)
  let b (i : Fin m) := image f (upperRoot (K := K) i)
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero 0)
  have hh : bracket h x = x := by
    change bracket (image f (grading K (m + 1))) (image f (root 0)) = _
    rw [bracket_image, gradeRoot]
    rfl
  have hxa (i : Fin m) : Commute x (a i) := by
    apply bracket_zero.mp
    change bracket (image f (root 0)) (image f (shiftRoot (K := K) i)) = 0
    rw [bracket_image, root_shift]
    simp [image]
  have hxb (i : Fin m) : Commute x (b i) := by
    apply bracket_zero.mp
    change bracket (image f (root 0)) (image f (upperRoot (K := K) i)) = 0
    rw [bracket_image, root_upper]
    simp [image]
  have hha (i : Fin m) : Commute h (a i) := by
    apply bracket_zero.mp
    change bracket (image f (grading K (m + 1))) (image f (shiftRoot (K := K) i)) = 0
    rw [bracket_image, grade_shift]
    simp [image]
  have hhb (i : Fin m) : bracket h (b i) = b i := by
    change bracket (image f (grading K (m + 1))) (image f (upperRoot (K := K) i)) = image f (upperRoot (K := K) i)
    rw [bracket_image, grade_upper]
  have hab (i j : Fin m) : bracket (a i) (b j) = if i = j then x else 0 := by
    change bracket (image f (shiftRoot (K := K) i)) (image f (upperRoot (K := K) j)) = _
    rw [bracket_image, shift_upper]
    split_ifs <;> simp [x, image, posCoordinate]
  have hbb (i j : Fin m) : Commute (b i) (b j) := by
    apply bracket_zero.mp
    change bracket (image f (upperRoot (K := K) i)) (image f (upperRoot (K := K) j)) = 0
    rw [bracket_image, upper_upper]
    simp [image]
  have haa (i j : Fin m) : Commute (a i) (a j) := by
    apply bracket_zero.mp
    change bracket (image f (shiftRoot (K := K) i)) (image f (shiftRoot (K := K) j)) = 0
    rw [bracket_image, shift_shift]
    simp [image]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    change Commute (x⁻¹ * b i) (x⁻¹ * b j)
    exact (((Commute.refl x⁻¹).mul_right (hxb j).inv_left₀).mul_left
      ((hxb i).symm.inv_right₀.mul_right (hbb i j)))
  · exact fun i j => (haa i j).eq
  · intro i j
    have he : bracket (a i) (x⁻¹ * b j) = if i = j then 1 else 0 := by
      rw [bracket_mul, bracket_zero.mpr (hxa i).symm.inv_right₀, hab]
      split_ifs <;> simp [hx]
    change a i * (x⁻¹ * b j) = (x⁻¹ * b j) * a i + _
    exact sub_eq_iff_eq_add'.mp he
  · intro i
    let z := x⁻¹ * b i
    have hxz : Commute x z := (Commute.refl x).inv_right₀.mul_right (hxb i)
    have hz : x * z = b i := mul_inv_cancel_left₀ hx _
    have hhz : Commute h z := by
      apply bracket_zero.mp
      have he := bracket_mul h x z
      rw [hz, hhb, hh, hz] at he
      have he0 : b i + 0 = b i + x * bracket h z := (add_zero _).trans he
      exact (mul_eq_zero.mp (add_left_cancel he0).symm).resolve_left hx
    exact joint_mem hxz (hxz.inv_left₀.mul_left hhz)
  · intro i
    exact joint_mem (hxa i) ((hxa i).inv_left₀.mul_left (hha i))

end OMA.P_mo_365710_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1.H1 := by
  intro K _ _ m D _ _ f hf
  have hx : posCoordinate f 0 ≠ 0 := image_nonzero f hf (rootNonzero 0)
  refine ⟨pair_of_bracket hx ?_, OMA.P_mo_365710_R1_H4_R1_H3_R1_H1.contactPairs f hf⟩
  change bracket (image f (grading K (m + 1))) (image f (root 0)) = image f (root 0)
  rw [bracket_image, gradeRoot]
