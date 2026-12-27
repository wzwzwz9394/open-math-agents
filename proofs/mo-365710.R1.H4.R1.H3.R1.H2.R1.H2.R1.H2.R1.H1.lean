import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
open OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
open private pivot position derivative complement residual weight diagonalWeight diagonalElement
  extraPosition extraEuler extraDerivative from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
open private Sp U root rootMat grading gradeMat image bracket upperRoot shiftRoot
  posCoordinate diffCoordinate contactPosition contactDerivative PairCentralizer
  SystemCentralizer from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1
private def diagonal {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1 + 1) :=
  ⟨fromBlocks (Matrix.single i.succ.succ i.succ.succ 1) 0 0
    (-Matrix.single i.succ.succ i.succ.succ 1), diagonalMem i⟩

private def scaledRoot {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1 + 1) :=
  ⟨fromBlocks 0 (Matrix.single (pivot m) i.succ.succ 2 +
    Matrix.single i.succ.succ (pivot m) 2) 0 0, scaledRootMem i⟩

section Matrices

variable {K : Type} [Field K] [CharZero K] {m : ℕ}

private abbrev X : Sp K (m + 1) := root 0

private theorem XXy (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1)), upperRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, upperRoot, fromBlocks_multiply]

private theorem Xq (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1)), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero i,
    Ne.symm (Fin.succ_ne_zero i)]

private theorem hy (i : Fin m) : ⁅grading K (m + 1), upperRoot (K := K) i⁆ = upperRoot (K := K) i := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, upperRoot]
    using gradeBlocks (K := K) 0 (Matrix.single 0 i.succ 1 + Matrix.single i.succ 0 1) 0 0

private theorem hq (i : Fin m) : ⁅grading K (m + 1), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, shiftRoot]
    using gradeBlocks (K := K) (Matrix.single 0 i.succ (2 : K)⁻¹) 0 0
      (-Matrix.single i.succ 0 (2 : K)⁻¹)

private theorem qy (i j : Fin m) :
    ⁅shiftRoot (K := K) i, upperRoot (K := K) j⁆ = if i = j then X (K := K) else 0 := by
  apply Subtype.ext
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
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

private theorem nePivot (i : Fin m) : i.succ.succ ≠ pivot m :=
  (Fin.succ_injective _).ne (Fin.succ_ne_zero i)

private theorem neOne (i : Fin m) : i.succ.succ ≠ (1 : Fin (m + 1 + 1)) := by
  simpa [pivot] using nePivot i

private theorem Xk (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1 + 1)), diagonal (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, diagonal, fromBlocks_multiply, Fin.succ_ne_zero,
    Ne.symm (Fin.succ_ne_zero _)]

private theorem qz (l : Fin (m + 1)) (i : Fin m) :
    ⁅shiftRoot (K := K) l, scaledRoot (K := K) i⁆ =
      (if l = i.succ then upperRoot (K := K) 0 else 0) + (if l = 0 then upperRoot (K := K) i.succ else 0) := by
  have hl : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have hr : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  by_cases hli : l = i.succ
  · subst l
    simp only [if_pos rfl, if_neg (Fin.succ_ne_zero i), add_zero]
    apply Subtype.ext
    change (shiftRoot (K := K) i.succ).val * (scaledRoot (K := K) i).val -
      (scaledRoot (K := K) i).val * (shiftRoot (K := K) i.succ).val = _
    rw [sub_eq_add_neg]
    simp [shiftRoot, scaledRoot, upperRoot, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_add, mul_add, add_mul, nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, hl, hr, add_comm]
  · by_cases hl0 : l = 0
    · subst l
      simp only [if_neg hli, if_pos rfl, zero_add]
      apply Subtype.ext
      change (shiftRoot (K := K) (0 : Fin (m + 1))).val * (scaledRoot (K := K) i).val -
        (scaledRoot (K := K) i).val * (shiftRoot (K := K) (0 : Fin (m + 1))).val = _
      rw [sub_eq_add_neg]
      simp [shiftRoot, scaledRoot, upperRoot, fromBlocks_multiply, fromBlocks_neg,
        fromBlocks_add, mul_add, add_mul, nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, hl, hr, add_comm]
    · simp only [if_neg hli, if_neg hl0, add_zero]
      apply Subtype.ext
      have h1 : l.succ ≠ i.succ.succ := (Fin.succ_injective _).ne hli
      have h2 : l.succ ≠ pivot m := (Fin.succ_injective _).ne hl0
      have h2' : l.succ ≠ (1 : Fin (m + 1 + 1)) := by simpa [pivot] using h2
      simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        shiftRoot, scaledRoot, fromBlocks_multiply, add_mul, mul_add, h1, h1.symm, h2, h2.symm, h2', h2'.symm]

private theorem ky (i : Fin m) (l : Fin (m + 1)) :
    ⁅diagonal (K := K) i, upperRoot (K := K) l⁆ = if i.succ = l then upperRoot (K := K) l else 0 := by
  by_cases hil : i.succ = l
  · subst l
    rw [if_pos rfl]
    apply Subtype.ext
    change (diagonal (K := K) i).val * (upperRoot (K := K) i.succ).val -
      (upperRoot (K := K) i.succ).val * (diagonal (K := K) i).val = _
    rw [sub_eq_add_neg]
    simp [diagonal, upperRoot, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add,
      add_mul, mul_add, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), add_comm]
  · rw [if_neg hil]
    apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne hil
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, upperRoot, fromBlocks_multiply, add_mul, mul_add, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), hne, hne.symm]

private theorem kq (i : Fin m) (l : Fin (m + 1)) :
    ⁅diagonal (K := K) i, shiftRoot (K := K) l⁆ = if i.succ = l then -shiftRoot (K := K) l else 0 := by
  by_cases hil : i.succ = l
  · subst l
    rw [if_pos rfl]
    apply Subtype.ext
    change (diagonal (K := K) i).val * (shiftRoot (K := K) i.succ).val -
      (shiftRoot (K := K) i.succ).val * (diagonal (K := K) i).val =
        -(shiftRoot (K := K) i.succ).val
    simp [diagonal, shiftRoot, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_add,
      fromBlocks_neg, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  · rw [if_neg hil]
    apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne hil
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), hne, hne.symm]

private def lower : Sp K (m + 1) :=
  ⟨fromBlocks 0 0 (Matrix.single 0 0 1) 0, by simp [blockMem, Matrix.transpose_single]⟩

private def cross (i : Fin m) : Sp K (m + 1) :=
  ⟨fromBlocks (Matrix.single i.succ 0 1) 0 0 (-Matrix.single 0 i.succ 1), by
    simp [blockMem, Matrix.transpose_single]⟩

private theorem ylower (i : Fin m) : ⁅upperRoot (K := K) i, lower (K := K)⁆ = cross (K := K) i := by
  apply Subtype.ext
  change (upperRoot (K := K) i).val * (lower : Sp K (m + 1)).val -
    (lower : Sp K (m + 1)).val * (upperRoot (K := K) i).val = (cross (K := K) i).val
  simp [upperRoot, lower, cross, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_add,
    fromBlocks_neg, mul_add, add_mul, Fin.succ_ne_zero i, Ne.symm (Fin.succ_ne_zero i)]

private theorem diagLeft {n : ℕ} (w : Fin n → K) (i j : Fin n) (a : K) :
    Matrix.diagonal w * Matrix.single i j a = Matrix.single i j (w i * a) := by
  ext u v
  by_cases h : u = i
  · subst u
    simp [Matrix.diagonal_mul, Matrix.single, mul_ite]
  · simp [Matrix.diagonal_mul, Matrix.single, h, Ne.symm h]

private theorem diagRight {n : ℕ} (w : Fin n → K) (i j : Fin n) (a : K) :
    Matrix.single i j a * Matrix.diagonal w = Matrix.single i j (a * w j) := by
  ext u v
  by_cases h : v = j
  · subst v
    simp [Matrix.mul_diagonal, Matrix.single, ite_mul]
  · simp [Matrix.mul_diagonal, Matrix.single, h, Ne.symm h]

private theorem negSingle {n : ℕ} (i j : Fin n) (a : K) :
    -(Matrix.single i j a) = Matrix.single i j (-a) := by
  ext u v
  simp [Matrix.single, neg_ite]

private theorem hroot (j : Fin (m + 1 + 1)) :
    ⁅diagonalElement K m, root (K := K) j⁆ = (2 * diagonalWeight j : K) • root j := by
  apply Subtype.ext
  change (diagonalElement K m).val * rootMat j - rootMat j * (diagonalElement K m).val =
    (2 * diagonalWeight j : K) • rootMat j
  simp [-Matrix.fromBlocks_diagonal, diagonalElement, rootMat, fromBlocks_multiply, mul_neg, fromBlocks_smul,
    sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, diagLeft, diagRight,
    negSingle, ← Matrix.single_add, Matrix.smul_single, two_mul]

private theorem hu (j : Fin (m + 1)) :
    ⁅diagonalElement K m, upperRoot (K := K) j⁆ = (weight j : K) • upperRoot j := by
  apply Subtype.ext
  change (diagonalElement K m).val * (upperRoot j).val - (upperRoot j).val *
    (diagonalElement K m).val = (weight j : K) • (upperRoot j).val
  simp [-Matrix.fromBlocks_diagonal, diagonalElement, upperRoot, diagonalWeight, fromBlocks_multiply, mul_neg,
    fromBlocks_smul, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, diagLeft, diagRight,
    add_mul, mul_add, smul_add, Matrix.smul_single, negSingle, add_comm]

private theorem hshift (j : Fin (m + 1)) :
    ⁅diagonalElement K m, shiftRoot (K := K) j⁆ = -(weight j : K) • shiftRoot j := by
  apply Subtype.ext
  change (diagonalElement K m).val * (shiftRoot j).val - (shiftRoot j).val *
    (diagonalElement K m).val = -(weight j : K) • (shiftRoot j).val
  simp [-Matrix.fromBlocks_diagonal, diagonalElement, shiftRoot, diagonalWeight, fromBlocks_multiply, mul_neg, neg_mul,
    fromBlocks_smul, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, diagLeft, diagRight,
    Matrix.smul_single, negSingle, mul_comm]

private theorem hscaled (j : Fin m) : ⁅diagonalElement K m, scaledRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  change (diagonalElement K m).val * (scaledRoot j).val - (scaledRoot j).val *
    (diagonalElement K m).val = 0
  have h1 : Fin.cases (motive := fun _ => K) 0 (weight (m := m)) (1 : Fin (m + 1 + 1)) = 1 := rfl
  simp [-Matrix.fromBlocks_diagonal, diagonalElement, scaledRoot, pivot, diagonalWeight, weight,
    Fin.succ_ne_zero, fromBlocks_multiply, mul_neg, fromBlocks_neg, fromBlocks_add, sub_eq_add_neg,
    diagLeft, diagRight, add_mul, mul_add, h1, negSingle, add_assoc, add_left_comm, add_comm]

private theorem hdiag (j : Fin m) : ⁅diagonalElement K m, diagonal (K := K) j⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, -Matrix.fromBlocks_diagonal, diagonalElement,
    diagonal, fromBlocks_multiply, mul_neg, neg_mul, diagLeft, diagRight]

private theorem qroot (j : Fin (m + 1)) :
    ⁅shiftRoot (K := K) j, root (K := K) (pivot m)⁆ =
      if j = 0 then (2 : K)⁻¹ • upperRoot (K := K) (0 : Fin (m + 1)) else 0 := by
  by_cases hj : j = 0
  · subst j
    apply Subtype.ext
    rw [if_pos rfl]
    change (shiftRoot (K := K) (0 : Fin (m + 1))).val * rootMat (pivot m) -
      rootMat (pivot m) * (shiftRoot (K := K) (0 : Fin (m + 1))).val = _
    simp [shiftRoot, upperRoot, rootMat, pivot, fromBlocks_multiply, sub_eq_add_neg,
      fromBlocks_add, fromBlocks_neg, fromBlocks_smul, Matrix.smul_single, smul_add]
  · rw [if_neg hj]
    have h : j.succ ≠ pivot m := (Fin.succ_injective _).ne hj
    apply Subtype.ext
    have h' : j.succ ≠ (1 : Fin (m + 1 + 1)) := by simpa [pivot] using h
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      shiftRoot, root, rootMat, fromBlocks_multiply, h', h'.symm]

private theorem diagRoot (j : Fin m) : ⁅diagonal (K := K) j, root (K := K) (pivot m)⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, diagonal,
    root, rootMat, fromBlocks_multiply, neOne j, (neOne j).symm]

private theorem rootLower : ⁅root (K := K) (pivot m), lower (K := K) (m := m + 1)⁆ = 0 := by
  have h : pivot m ≠ 0 := Fin.succ_ne_zero _
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, root, rootMat,
    lower, fromBlocks_multiply, h, h.symm]

private theorem crossNonzero :
    ⁅upperRoot (K := K) (0 : Fin (m + 1)), cross (K := K) (0 : Fin (m + 1))⁆ ≠ 0 := by
  intro he
  have h := congrArg (fun a : Sp K (m + 1 + 1) =>
    a.val (Sum.inl (pivot m)) (Sum.inr (pivot m))) he
  change (((upperRoot (K := K) (0 : Fin (m + 1))).val *
    (cross (K := K) (0 : Fin (m + 1))).val -
    (cross (K := K) (0 : Fin (m + 1))).val *
    (upperRoot (K := K) (0 : Fin (m + 1))).val)
    (Sum.inl (pivot m)) (Sum.inr (pivot m))) = 0 at h
  simp [upperRoot, cross, fromBlocks_multiply, fromBlocks_neg, add_mul, mul_add,
    pivot, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)] at h
  norm_num [Matrix.single] at h

end Matrices

section Algebra

variable {D : Type} [DivisionRing D]

private theorem brSub (a b c : D) :
    bracket a (b - c) = bracket a b - bracket a c := by
  unfold bracket
  noncomm_ring

private theorem brSwap (a b : D) : bracket a b = -bracket b a := by
  unfold bracket
  abel

private theorem scaledCommute {x a b : D} (ha : Commute x a) (hb : Commute x b)
    (hab : Commute a b) : Commute (x⁻¹ * a) (x⁻¹ * b) :=
  (((Commute.refl x⁻¹).mul_right hb.inv_left₀).mul_left
    (ha.symm.inv_right₀.mul_right hab))

private theorem weightCommute {h x a : D} (hx : x ≠ 0)
    (hh : bracket h x = x) (ha : bracket h a = a) : Commute h (x⁻¹ * a) := by
  apply bracket_zero.mp
  have e := bracket_mul h x (x⁻¹ * a)
  rw [mul_inv_cancel_left₀ hx, ha, hh, mul_inv_cancel_left₀ hx] at e
  exact (mul_eq_zero.mp (add_left_cancel ((add_zero a).trans e)).symm).resolve_left hx

private theorem systemMem {p q : Fin m → D} {z : D}
    (hp : ∀ i, Commute (p i) z) (hq : ∀ i, Commute (q i) z) :
    z ∈ SystemCentralizer p q := by
  apply Subring.mem_centralizer_iff.mpr
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hp i
  · exact hq i

private theorem brSubLeft (a b c : D) :
    bracket (a - b) c = bracket a c - bracket b c := by
  unfold bracket
  noncomm_ring

private theorem brMulLeft (a b c : D) :
    bracket (a * b) c = a * bracket b c + bracket a c * b := by
  unfold bracket
  noncomm_ring

private theorem brSumLeft {ι : Type} (s : Finset ι) (a : ι → D) (b : D) :
    bracket (∑ i ∈ s, a i) b = ∑ i ∈ s, bracket (a i) b := by
  simp only [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem scalarCommutes {K : Type} [Field K] [Algebra K D] (c : K) (a : D) :
    Commute (algebraMap K D c) a := Algebra.commutes c a

private theorem brScalarLeft {K : Type} [Field K] [Algebra K D] (c : K) (a b : D) :
    bracket (algebraMap K D c * a) b = algebraMap K D c * bracket a b := by
  rw [brMulLeft, bracket_zero.mpr (Algebra.commutes c b), zero_mul, add_zero]

private theorem brScalarRight {K : Type} [Field K] [Algebra K D] (c : K) (a b : D) :
    bracket a (algebraMap K D c * b) = algebraMap K D c * bracket a b := by
  rw [bracket_mul, bracket_zero.mpr (Algebra.commutes c a).symm, zero_mul, zero_add]

private theorem centralizerInv {s : Set D} {a : D} (ha : a ∈ Subring.centralizer s) :
    a⁻¹ ∈ Subring.centralizer s :=
  Subring.mem_centralizer_iff.mpr fun b hb =>
    (show Commute b a from Subring.mem_centralizer_iff.mp ha b hb).inv_right₀

end Algebra

section Coordinates

variable {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D] {m : ℕ}

private theorem imageZero (f : U K (m + 1) →ₐ[K] D) : image f 0 = 0 := by simp [image]

private theorem imageAdd (f : U K (m + 1) →ₐ[K] D) (a b : Sp K (m + 1)) :
    image f (a + b) = image f a + image f b := by simp [image]

private theorem imageNeg (f : U K (m + 1) →ₐ[K] D) (a : Sp K (m + 1)) :
    image f (-a) = -image f a := by simp [image]

private theorem imageCommute {n : ℕ} (f : U K n →ₐ[K] D) {a b : Sp K n}
    (h : ⁅a, b⁆ = 0) : Commute (image f a) (image f b) := by
  apply bracket_zero.mp
  rw [bracket_image, h]
  simp [image]


private theorem imageWeight {n : ℕ} (f : U K n →ₐ[K] D) {a b : Sp K n} {c : K}
    (h : ⁅a, b⁆ = c • b) : bracket (image f a) (image f b) = algebraMap K D c * image f b := by
  rw [bracket_image, h]
  simp [image, Algebra.smul_def]

set_option synthInstance.maxHeartbeats 120000 in
private theorem positionNonzero (f : U K (m + 1 + 1) →ₐ[K] D) (hf : Function.Injective f) :
    extraPosition f ≠ 0 := by
  intro hw
  let x := posCoordinate f 0
  let a := image f (upperRoot (0 : Fin (m + 1)))
  let b := posCoordinate f (pivot m)
  let c := algebraMap K D ((4 : K)⁻¹)
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero 0)
  have hxa : Commute x a := imageCommute f (XXy 0)
  have he : x⁻¹ * b = c * ((x⁻¹ * a) * (x⁻¹ * a)) := sub_eq_zero.mp hw
  have he' := congrArg (fun y : D => x * (x * y)) he
  change x * (x * (x⁻¹ * b)) = x * (x * (c * ((x⁻¹ * a) * (x⁻¹ * a)))) at he'
  have hxc : x * c = c * x := (Algebra.commutes ((4 : K)⁻¹) x).symm
  rw [mul_inv_cancel_left₀ hx, ← mul_assoc x c, hxc, mul_assoc c x,
    ← mul_assoc x c, hxc, mul_assoc c x, ← mul_assoc x (x⁻¹ * a),
    mul_inv_cancel_left₀ hx, ← mul_assoc x a, hxa.eq, mul_assoc a x,
    mul_inv_cancel_left₀ hx] at he'
  let ι := UniversalEnvelopingAlgebra.ι K (L := Sp K (m + 1 + 1))
  have hU : ι (root 0) * ι (root (pivot m)) =
      (4 : K)⁻¹ • (ι (upperRoot 0) * ι (upperRoot 0)) := by
    apply hf
    simpa only [map_mul, map_smul, Algebra.smul_def, f.commutes, ι, posCoordinate, image, x, a, b, c] using he'
  let rep := UniversalEnvelopingAlgebra.lift K (LieAlgebra.ad K (Sp K (m + 1 + 1)))
  have hz := congrArg (fun u : U K (m + 1 + 1) => rep u lower) hU
  change (rep (_ * _)) lower = (rep (_ • (_ * _))) lower at hz
  simp only [map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, rep, ι,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieAlgebra.ad_apply, rootLower, lie_zero, ylower] at hz
  have hc : (4 : K)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  exact crossNonzero ((smul_eq_zero.mp hz.symm).resolve_left hc)

private theorem qCommute (f : U K (m + 1 + 1) →ₐ[K] D) (i j : Fin (m + 1)) :
    Commute (contactDerivative f i) (contactDerivative f j) := by
  apply imageCommute f
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, shiftRoot,
    fromBlocks_multiply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private theorem allUpperCommute {n : ℕ} {a b : Sp K n}
    (f : U K n →ₐ[K] D) {A B : Matrix (Fin n) (Fin n) K}
    (ha : a.val = fromBlocks 0 A 0 0) (hb : b.val = fromBlocks 0 B 0 0) :
    Commute (image f a) (image f b) := by
  apply imageCommute f
  apply Subtype.ext
  change a.val * b.val - b.val * a.val = 0
  simp [ha, hb, fromBlocks_multiply]

private theorem imageEuler {z p q : Fin (m + 1) → D}
    (hp : ∀ i j, Commute (p i) (p j)) (hq : ∀ i j, Commute (q i) (q j))
    (hqp : ∀ i j, bracket (q i) (p j) = if i = j then 1 else 0)
    (j : Fin (m + 1)) (hpz : ∀ i, Commute (z i) (p j)) (hqz : ∀ i, Commute (z i) (q j)) :
    bracket (∑ i : Fin (m + 1), z i * (p i * q i)) (p j) = z j * p j
      ∧ bracket (∑ i : Fin (m + 1), z i * (p i * q i)) (q j) = -(z j * q j) := by
  constructor
  · rw [brSumLeft]
    have e (i : Fin (m + 1)) : bracket (z i * (p i * q i)) (p j) =
        if i = j then z j * p j else 0 := by
      rw [brMulLeft, bracket_zero.mpr (hpz i), zero_mul, add_zero,
        brMulLeft, bracket_zero.mpr (hp i j), hqp, zero_mul, add_zero]
      split_ifs with hij <;> simp [hij]
    simp [e]
  · rw [brSumLeft]
    have e (i : Fin (m + 1)) : bracket (z i * (p i * q i)) (q j) =
        if i = j then -(z j * q j) else 0 := by
      rw [brMulLeft, bracket_zero.mpr (hqz i), zero_mul, add_zero,
        brMulLeft, bracket_zero.mpr (hq i j), brSwap (p i) (q j), hqp, mul_zero, zero_add]
      by_cases hij : i = j
      · subst i; simp
      · simp [hij, Ne.symm hij]
    simp [e]

set_option maxHeartbeats 1200000 in
private theorem commutation (f : U K (m + 1 + 1) →ₐ[K] D) (hf : Function.Injective f) :
    extraPosition f ∈ residual f ∧ extraDerivative f ∈ residual f ∧
      extraDerivative f * extraPosition f = extraPosition f * extraDerivative f + 1 := by
  let x := posCoordinate f 0
  let g := image f (grading K (m + 1 + 1))
  let h := image f (diagonalElement K m)
  let r := posCoordinate f (pivot m)
  let a (i : Fin (m + 1)) := image f (upperRoot i)
  let k (i : Fin m) := image f (diagonal i)
  let z (i : Fin m) := image f (scaledRoot i)
  let p := contactPosition f
  let q := contactDerivative f
  let t (i : Fin m) := x⁻¹ * z i
  let v := x⁻¹ * r
  let c (i : Fin (m + 1)) := algebraMap K D (weight i)
  let E := ∑ i : Fin (m + 1), c i * (p i * q i)
  let w := extraPosition f
  let e := extraEuler f
  let c₂ := algebraMap K D ((2 : K)⁻¹)
  let c₄ := algebraMap K D ((4 : K)⁻¹)
  have hw : w = v - c₄ * (p 0 * p 0) := rfl
  have he : e = h - E := rfl
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero 0)
  have hxa (i) : Commute x (a i) := allUpperCommute f rfl rfl
  have hxr : Commute x r := allUpperCommute f rfl rfl
  have hxq (i) : Commute x (q i) := imageCommute f (Xq i)
  have hxp (i) : Commute x (p i) := (Commute.refl x).inv_right₀.mul_right (hxa i)
  have hxv : Commute x v := (Commute.refl x).inv_right₀.mul_right hxr
  have hpp (i j) : Commute (p i) (p j) :=
    scaledCommute (hxa i) (hxa j) (allUpperCommute f rfl rfl)
  have hqq (i j) : Commute (q i) (q j) := qCommute f i j
  have hpv (i) : Commute (p i) v := scaledCommute (hxa i) hxr (allUpperCommute f rfl rfl)
  have hpt (l) (i) : Commute (p l) (t i) :=
    scaledCommute (hxa l) (allUpperCommute f rfl rfl) (allUpperCommute f rfl rfl)
  have htv (i) : Commute (t i) v :=
    scaledCommute (allUpperCommute f rfl rfl) hxr (allUpperCommute f rfl rfl)
  have hqp (i j) : bracket (q i) (p j) = if i = j then 1 else 0 := by
    change bracket (q i) (x⁻¹ * a j) = _
    rw [bracket_mul, bracket_zero.mpr (hxq i).symm.inv_right₀]
    change 0 * a j + x⁻¹ * bracket (image f (shiftRoot i)) (image f (upperRoot j)) = _
    rw [bracket_image, qy]
    by_cases hij : i = j
    · simp only [if_pos hij, zero_mul, zero_add]
      exact inv_mul_cancel₀ hx
    · simp [hij, imageZero]
  have hqt (l : Fin (m + 1)) (i : Fin m) :
      bracket (q l) (t i) = (if l = i.succ then p 0 else 0) + (if l = 0 then p i.succ else 0) := by
    change bracket (q l) (x⁻¹ * z i) = _
    rw [bracket_mul, bracket_zero.mpr (hxq l).symm.inv_right₀]
    change 0 * z i + x⁻¹ * bracket (image f (shiftRoot l)) (image f (scaledRoot i)) = _
    rw [bracket_image, qz, imageAdd, mul_add, zero_mul, zero_add]
    by_cases h1 : l = i.succ <;> by_cases h2 : l = 0 <;>
      simp [h1, h2, imageZero, p, contactPosition, x, Ne.symm (Fin.succ_ne_zero i)]
  have hqv (i) : bracket (q i) v = if i = 0 then c₂ * p 0 else 0 := by
    change bracket (q i) (x⁻¹ * r) = _
    rw [bracket_mul, bracket_zero.mpr (hxq i).symm.inv_right₀]
    change 0 * r + x⁻¹ * bracket (image f (shiftRoot i)) (image f (root (pivot m))) = _
    rw [bracket_image, qroot]
    by_cases hi : i = 0
    · simp only [if_pos hi, zero_mul, zero_add]
      have ha : image f ((2 : K)⁻¹ • upperRoot (0 : Fin (m + 1))) = c₂ * a 0 := by
        simp only [image, map_smul, Algebra.smul_def, map_mul, f.commutes, c₂, a]
      rw [ha, ← mul_assoc, (Algebra.commutes ((2 : K)⁻¹) x⁻¹).symm, mul_assoc]
      rfl
    · simp [hi, imageZero]
  have hTwo : c₄ + c₄ = c₂ := by
    rw [← map_add]
    congr 1
    field_simp <;> ring
  have hpw (i) : Commute (p i) w := by
    rw [hw]
    exact (hpv i).sub_right ((scalarCommutes _ _).symm.mul_right ((hpp i 0).mul_right (hpp i 0)))
  have hqw (i) : Commute (q i) w := by
    apply bracket_zero.mp
    rw [hw, brSub, hqv, brScalarRight, bracket_mul, hqp]
    by_cases hi : i = 0
    · change (if i = 0 then c₂ * p 0 else 0) -
          c₄ * ((if i = 0 then 1 else 0) * p 0 + p 0 * (if i = 0 then 1 else 0)) = 0
      simp only [hi, if_pos, one_mul, mul_one, mul_add, ← add_mul, hTwo, sub_self]
    · simp [hi]
  have hkw (i) : Commute (k i) w := by
    have hkx : Commute (k i) x := (imageCommute f (Xk i)).symm
    have hkr : Commute (k i) r := imageCommute f (diagRoot i)
    have hka : Commute (k i) (a 0) :=
      imageCommute f (by simpa [Fin.succ_ne_zero] using (ky (K := K) i 0))
    have hkp : Commute (k i) (p 0) := hkx.inv_right₀.mul_right hka
    rw [hw]
    exact (hkx.inv_right₀.mul_right hkr).sub_right
      ((scalarCommutes _ _).symm.mul_right (hkp.mul_right hkp))
  have htw (i) : Commute (t i) w := by
    rw [hw]
    exact (htv i).sub_right ((scalarCommutes _ _).symm.mul_right
      ((hpt 0 i).symm.mul_right (hpt 0 i).symm))
  have hposw (i) : Commute (position f i) w :=
    (htw i).sub_left ((hpw i.succ).mul_left (hpw 0))
  have hderw (i) : Commute (derivative f i) w :=
    (hposw i).inv_left₀.mul_left ((hkw i).sub_left ((hpw i.succ).mul_left (hqw i.succ)))
  have hgx : bracket g x = x := by
    change bracket (image f _) (image f _) = image f _
    rw [bracket_image, gradeRoot]
  have hgr : bracket g r = r := by
    change bracket (image f _) (image f _) = image f _
    rw [bracket_image, gradeRoot]
  have hgp (i) : Commute g (p i) :=
    weightCommute hx hgx ((bracket_image f _ _).trans (congrArg (image f) (hy i)))
  have hgq (i) : Commute g (q i) := imageCommute f (hq i)
  have hgv : Commute g v := weightCommute hx hgx hgr
  have hxw : Commute x w := by
    rw [hw]
    exact hxv.sub_right ((scalarCommutes _ _).symm.mul_right ((hxp 0).mul_right (hxp 0)))
  have hgw : Commute g w := by
    rw [hw]
    exact hgv.sub_right ((scalarCommutes _ _).symm.mul_right ((hgp 0).mul_right (hgp 0)))
  have hhx : Commute h x := imageCommute f (by simpa [diagonalWeight] using hroot (K := K) (m := m) 0)
  have hgh : Commute g h := by
    apply imageCommute f
    apply Subtype.ext
    let M := Matrix.diagonal (diagonalWeight (K := K) (m := m))
    change gradeMat K (m + 1 + 1) * fromBlocks M 0 0 (-M) -
      fromBlocks M 0 0 (-M) * gradeMat K (m + 1 + 1) = 0
    rw [gradeBlocks]
    simp
  have hhp (i) : bracket h (p i) = c i * p i := by
    change bracket h (x⁻¹ * a i) = _
    rw [bracket_mul, bracket_zero.mpr hhx.inv_right₀, imageWeight f (hu i),
      zero_mul, zero_add, ← mul_assoc, (Algebra.commutes (weight i : K) x⁻¹).symm, mul_assoc]
    rfl
  have hhq (i) : bracket h (q i) = -(c i * q i) := by
    change bracket (image f (diagonalElement K m)) (image f (shiftRoot i)) =
      -(algebraMap K D (weight i) * image f (shiftRoot i))
    simpa only [map_neg, neg_mul] using imageWeight f (hshift i)
  have hEp (i) : bracket E (p i) = c i * p i :=
    (imageEuler hpp hqq hqp i (fun j => Algebra.commutes _ _) (fun j => Algebra.commutes _ _)).1
  have hEq (i) : bracket E (q i) = -(c i * q i) :=
    (imageEuler hpp hqq hqp i (fun j => Algebra.commutes _ _) (fun j => Algebra.commutes _ _)).2
  have hep (i) : Commute e (p i) := bracket_zero.mp (by rw [he, brSubLeft, hhp, hEp, sub_self])
  have heq (i) : Commute e (q i) := bracket_zero.mp (by rw [he, brSubLeft, hhq, hEq, sub_self])
  have hxe : Commute x e := by
    rw [he]
    apply hhx.symm.sub_right
    exact Commute.sum_right _ _ _ fun i _ =>
      (scalarCommutes _ _).symm.mul_right ((hxp i).mul_right (hxq i))
  have hge : Commute g e := by
    rw [he]
    apply hgh.sub_right
    exact Commute.sum_right _ _ _ fun i _ =>
      (scalarCommutes _ _).symm.mul_right ((hgp i).mul_right (hgq i))
  have hkE (i) : Commute (k i) E := by
    have hkx : Commute (k i) x := (imageCommute f (Xk i)).symm
    apply Commute.sum_right
    intro l _
    apply (scalarCommutes (weight l : K) (k i)).symm.mul_right
    have hp' : bracket (k i) (p l) = if i.succ = l then p l else 0 := by
      change bracket (k i) (x⁻¹ * a l) = _
      rw [bracket_mul, bracket_zero.mpr hkx.inv_right₀]
      change 0 * a l + x⁻¹ * bracket (image f (diagonal i)) (image f (upperRoot l)) = _
      rw [bracket_image, ky]
      split_ifs <;> simp [imageZero, p, contactPosition, x, a]
    have hq' : bracket (k i) (q l) = if i.succ = l then -(q l) else 0 := by
      change bracket (image f (diagonal i)) (image f (shiftRoot l)) = _
      rw [bracket_image, kq]
      split_ifs <;> simp [imageZero, imageNeg, q, contactDerivative]
    apply bracket_zero.mp
    rw [bracket_mul, hp', hq']
    split_ifs <;> simp
  have hek (i) : Commute e (k i) := by
    rw [he]
    exact (imageCommute f (hdiag i)).sub_left (hkE i).symm
  have hpPos (l) (i) : Commute (p l) (position f i) :=
    (hpt l i).sub_right ((hpp l i.succ).mul_right (hpp l 0))
  have hqPos (l) (i) : Commute (q l) (position f i) := by
    apply bracket_zero.mp
    change bracket (q l) (t i - p i.succ * p 0) = 0
    rw [brSub, hqt, bracket_mul]
    simp only [hqp]
    by_cases h1 : l = i.succ <;> by_cases h2 : l = 0 <;> simp [h1, h2]
  have hEPos (i) : Commute E (position f i) := by
    apply Commute.sum_left
    intro l _
    exact (scalarCommutes _ _).mul_left ((hpPos l i).mul_left (hqPos l i))
  have hhPos (i) : Commute h (position f i) := by
    have hht : Commute h (t i) := hhx.inv_right₀.mul_right (imageCommute f (hscaled i))
    have hprod : Commute h (p i.succ * p 0) := by
      apply bracket_zero.mp
      rw [bracket_mul, hhp, hhp]
      simp [c, weight, Fin.succ_ne_zero, neg_mul, ← mul_assoc]
    exact hht.sub_right hprod
  have hePos (i) : Commute e (position f i) := by
    rw [he]
    exact (hhPos i).sub_left (hEPos i)
  have heDer (i) : Commute e (derivative f i) :=
    (hePos i).inv_right₀.mul_right ((hek i).sub_right ((hep i.succ).mul_right (heq i.succ)))
  have hwB : w ∈ residual f :=
    ⟨⟨joint_mem hxw (hxw.inv_left₀.mul_left hgw), systemMem hpw hqw⟩,
      systemMem hposw hderw⟩
  have heB : e ∈ residual f :=
    ⟨⟨joint_mem hxe (hxe.inv_left₀.mul_left hge),
      systemMem (fun i => (hep i).symm) (fun i => (heq i).symm)⟩,
      systemMem (fun i => (hePos i).symm) (fun i => (heDer i).symm)⟩
  have hcB : c₂ ∈ residual f :=
    ⟨⟨joint_mem (Algebra.commutes _ _).symm (Algebra.commutes _ _).symm,
      systemMem (fun i => (Algebra.commutes _ _).symm) (fun i => (Algebra.commutes _ _).symm)⟩,
      systemMem (fun i => (Algebra.commutes _ _).symm) (fun i => (Algebra.commutes _ _).symm)⟩
  have hwiB : w⁻¹ ∈ residual f :=
    ⟨⟨centralizerInv hwB.1.1, centralizerInv hwB.1.2⟩, centralizerInv hwB.2⟩
  have hEw : Commute E w := by
    apply Commute.sum_left
    intro i _
    exact (scalarCommutes _ _).mul_left ((hpw i).mul_left (hqw i))
  have hhr : bracket h r = (2 : D) * r := by
    have hw₁ : diagonalWeight (K := K) (pivot m) = 1 := rfl
    change bracket (image f (diagonalElement K m)) (image f (root (pivot m))) =
      (2 : D) * image f (root (pivot m))
    simpa only [hw₁, mul_one, map_ofNat] using imageWeight f (hroot (K := K) (pivot m))
  have hhv : bracket h v = (2 : D) * v := by
    change bracket h (x⁻¹ * r) = _
    rw [bracket_mul, bracket_zero.mpr hhx.inv_right₀, hhr, zero_mul, zero_add]
    simp only [two_mul, mul_add, v]
  have hhp0 : bracket h (p 0) = p 0 := by simpa [c, weight] using hhp 0
  have hew : bracket e w = (2 : D) * w := by
    rw [he, brSubLeft, bracket_zero.mpr hEw, sub_zero, hw, brSub, hhv, brScalarRight,
      bracket_mul, hhp0]
    simp only [two_mul, mul_add, add_mul, add_sub_add_comm]
    rfl
  have hcTwo : c₂ * (2 : D) = 1 := by
    change algebraMap K D ((2 : K)⁻¹) * (2 : D) = 1
    rw [← map_ofNat (algebraMap K D) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  refine ⟨hwB, (residual f).mul_mem hwiB ((residual f).mul_mem hcB heB), ?_⟩
  apply pair_of_bracket (positionNonzero f hf)
  change bracket (c₂ * e) w = w
  rw [brScalarLeft, hew, ← mul_assoc, hcTwo, one_mul]

end Coordinates

end OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ m D _ _ f hf
  exact OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.commutation f hf
